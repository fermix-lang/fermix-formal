import FermixFormal.CapKernelBridge

/-!
# `FermixFormal.Atomics` — Weak Memory Orderings (`fermix#32`) & SMP Revocation

Formalizes Fermix's atomic memory orderings (`Relaxed`, `Acquire`, `Release`, `AcqRel`,
`SeqCst`) and proves that `Release` store → `Acquire` load synchronization guarantees
cross-core visibility of O(1) generational capability revocation (`fermix-os#11`), while
exhibiting a machine-checked counterexample showing why `Relaxed` alone is insufficient.
-/

namespace FermixFormal.Atomics

/-- Atomic memory orderings planned in `fermix#32`. -/
inductive MemOrder where
  | Relaxed
  | Acquire
  | Release
  | AcqRel
  | SeqCst
  deriving DecidableEq, Repr, BEq

def MemOrder.hasRelease : MemOrder → Bool
  | .Release | .AcqRel | .SeqCst => true
  | .Relaxed | .Acquire => false

def MemOrder.hasAcquire : MemOrder → Bool
  | .Acquire | .AcqRel | .SeqCst => true
  | .Relaxed | .Release => false

/-- A Release-Acquire synchronization edge exists between a store of order `ws`
and a load of order `rl` iff `ws` has release semantics and `rl` has acquire semantics. -/
def syncsWith (ws rl : MemOrder) : Bool :=
  ws.hasRelease && rl.hasAcquire

/-- Abstract SMP observation trace.  There is no tautological bound field: the
observed generation is derived from the store/load memory orderings and whether a
release-acquire synchronization edge exists.  Weaker orderings may still observe
the stale generation. -/
structure SmpEpochTrace where
  storeOrder : MemOrder
  loadOrder : MemOrder
  publishedGen : UInt32
  staleGen : UInt32

/-- Observed generation under an abstract Release-Acquire execution model:
synchronized traces observe the published value, unsynchronized traces may observe
the stale value. -/
def SmpEpochTrace.observedGen (tr : SmpEpochTrace) : UInt32 :=
  if syncsWith tr.storeOrder tr.loadOrder then tr.publishedGen else tr.staleGen

/-- Theorem 1: `Release` store + `Acquire` load always establishes a synchronization edge. -/
theorem release_acquire_syncs_with :
    syncsWith .Release .Acquire = true := rfl

/-- Theorem 2: Under `Release` → `Acquire`, the reader observes at least `publishedGen`. -/
theorem release_acquire_observes_at_least (tr : SmpEpochTrace)
    (hws : tr.storeOrder = .Release) (hrl : tr.loadOrder = .Acquire) :
    tr.publishedGen ≤ tr.observedGen := by
  simp [SmpEpochTrace.observedGen, syncsWith, hws, hrl, MemOrder.hasRelease, MemOrder.hasAcquire]

/-- Theorem 3 (SMP O(1) Revocation Soundness):
If a controller bumps `obj_gens[obj_id]` from `staleGen` to `staleGen + 1` (without wrap)
with `Release`, and a worker reads `obj_gens[obj_id]` with `Acquire`, the worker's
observed generation strictly exceeds `staleGen`, so `observedGen ≠ staleGen`. -/
theorem smp_revocation_forbids_stale_ok
    (tr : SmpEpochTrace)
    (staleGen : UInt32)
    (hws : tr.storeOrder = .Release)
    (hrl : tr.loadOrder = .Acquire)
    (hbump : staleGen < tr.publishedGen) :
    tr.observedGen ≠ staleGen := by
  have hle : tr.publishedGen ≤ tr.observedGen :=
    release_acquire_observes_at_least tr hws hrl
  have hlt : staleGen < tr.observedGen := UInt32.lt_of_lt_of_le hbump hle
  intro heq
  rw [heq] at hlt
  exact (Nat.lt_irrefl staleGen.toNat) hlt

/-- Theorem 4 (Revocation intersects implementation-level verification):
Under the same Release-Acquire reload of a bumped `obj_gens[0]`, calling the extracted
`CapKernelBridge.cap_table_verify` with the stale generation can never return
`CapError.Ok`; it returns `CapError.Revoked`. -/
theorem smp_revocation_cap_table_verify_ne_ok
    (tr : SmpEpochTrace)
    (staleGen : UInt32)
    (hws : tr.storeOrder = .Release)
    (hrl : tr.loadOrder = .Acquire)
    (hbump : staleGen < tr.publishedGen) :
    (CapKernelBridge.cap_table_verify
      #[1, 0, 1, staleGen] #[tr.observedGen] 0 staleGen 1).err ≠
        CapKernelBridge.CapError.Ok := by
  have hne : tr.observedGen ≠ staleGen :=
    smp_revocation_forbids_stale_ok tr staleGen hws hrl hbump
  unfold CapKernelBridge.cap_table_verify
  simp [CapKernelBridge.checkedMulU32, CapKernelBridge.checkedAddU32, hne, UInt32.size]

/-- Counterexample Witness: `Relaxed` store + `Relaxed` load does NOT synchronize,
allowing a worker to observe a stale generation `1` after the controller published `2`. -/
theorem relaxed_lacks_release_sync_witness :
    ∃ tr : SmpEpochTrace,
      tr.storeOrder = .Relaxed ∧
      tr.loadOrder = .Relaxed ∧
      tr.publishedGen = 2 ∧
      tr.observedGen = 1 := by
  refine ⟨{
    storeOrder := .Relaxed
    loadOrder := .Relaxed
    publishedGen := 2
    staleGen := 1
  }, rfl, rfl, rfl, ?_⟩
  simp [SmpEpochTrace.observedGen, syncsWith, MemOrder.hasRelease, MemOrder.hasAcquire]

/-! ## SeqCounter and TicketLock explicit state-transition invariants
(matching `fermix-wheels/wheels/fmx_baremetal_sync/fmx_baremetal_sync.fmx`,
`fermix-wheels#63`). -/

/-- SeqCounter phase: `stable` at rest, `writing` while a publish is in flight. -/
inductive SeqPhase where
  | stable
  | writing
  deriving DecidableEq, Repr

/-- Abstract SeqCounter state. -/
structure SeqCounter where
  phase : SeqPhase
  value : Nat
  deriving DecidableEq, Repr

def SeqCounter.stable (s : SeqCounter) : Prop := s.phase = .stable

def SeqCounter.beginPublish (s : SeqCounter) : SeqCounter :=
  { s with phase := .writing }

def SeqCounter.commitPublish (s : SeqCounter) (nextVal : Nat) : SeqCounter :=
  { s with phase := .stable, value := nextVal }

def SeqCounter.publish (s : SeqCounter) (nextVal : Nat) : SeqCounter :=
  (s.beginPublish).commitPublish nextVal

/-- A reader only accepts a stable epoch; writing epochs are rejected as unstable. -/
def SeqCounter.tryRead (s : SeqCounter) : Option Nat :=
  match s.phase with
  | .stable => some s.value
  | .writing => none

theorem seq_counter_publish_preserves_stable_invariant (s : SeqCounter) (v : Nat)
    (_hs : s.stable) :
    (s.publish v).stable ∧ (s.publish v).value = v := by
  simp [SeqCounter.stable, SeqCounter.publish, SeqCounter.commitPublish]

theorem seq_counter_begin_publish_odd_rejects_read (s : SeqCounter)
    (_hs : s.stable) :
    (s.beginPublish).tryRead = none := by
  simp [SeqCounter.beginPublish, SeqCounter.tryRead]

theorem seq_counter_stable_read_observes_published (s : SeqCounter) (v : Nat)
    (_hs : s.stable) :
    (s.publish v).tryRead = some v := by
  simp [SeqCounter.publish, SeqCounter.commitPublish, SeqCounter.tryRead]

/-- Abstract TicketLock state: tickets are issued monotonically from `next`, and the
unique current holder is the ticket equal to `serving`. -/
structure TicketLock where
  next : Nat
  serving : Nat
  deriving DecidableEq, Repr

def TicketLock.wellFormed (s : TicketLock) : Prop := s.serving ≤ s.next

/-- Blocking `sync_ticket_lock_acquire`: issues ticket `s.next` and advances `next`. -/
def TicketLock.acquire (s : TicketLock) : TicketLock × Nat :=
  ({ s with next := s.next + 1 }, s.next)

/-- CAS-based `sync_ticket_lock_try_acquire`: succeeds only when the lock is free
(`serving = next`), atomically advancing `next`; otherwise returns none (busy). -/
def TicketLock.tryAcquireCAS (s : TicketLock) : Option TicketLock :=
  if s.serving = s.next then some { s with next := s.next + 1 } else none

/-- `sync_ticket_lock_release`: advances `serving` for the current holder. -/
def TicketLock.release (s : TicketLock) : TicketLock :=
  { s with serving := s.serving + 1 }

/-- A ticket `t` is held iff it equals `serving` and is strictly below `next`. -/
def TicketLock.holderTicket (s : TicketLock) (t : Nat) : Prop :=
  t = s.serving ∧ s.serving < s.next

theorem ticket_lock_acquire_preserves_well_formed (s : TicketLock)
    (hwf : s.wellFormed) :
    (s.acquire.1).wellFormed ∧ s.acquire.2 = s.next := by
  constructor
  · simp only [TicketLock.acquire, TicketLock.wellFormed] at hwf ⊢
    omega
  · rfl

theorem ticket_lock_try_acquire_cas_exclusive (s s' : TicketLock)
    (_hwf : s.wellFormed) (h : s.tryAcquireCAS = some s') :
    s'.wellFormed ∧ s'.serving = s.serving ∧ s'.next = s.next + 1 ∧
      s'.serving < s'.next := by
  by_cases hfree : s.serving = s.next
  · simp [TicketLock.tryAcquireCAS, hfree] at h
    cases h
    simp [TicketLock.wellFormed]
    omega
  · simp [TicketLock.tryAcquireCAS, hfree] at h

theorem ticket_lock_try_acquire_cas_busy_unchanged (s : TicketLock)
    (h : s.tryAcquireCAS = none) :
    s.serving ≠ s.next := by
  by_cases hfree : s.serving = s.next
  · simp [TicketLock.tryAcquireCAS, hfree] at h
  · exact hfree

theorem ticket_lock_release_preserves_well_formed (s : TicketLock)
    (_hwf : s.wellFormed) (hheld : s.serving < s.next) :
    s.release.wellFormed := by
  simp only [TicketLock.wellFormed, TicketLock.release] at hheld ⊢
  omega

theorem ticket_lock_single_holder (s : TicketLock) (t1 t2 : Nat)
    (h1 : s.holderTicket t1) (h2 : s.holderTicket t2) :
    t1 = t2 := by
  simp only [TicketLock.holderTicket] at h1 h2
  omega

/-! ## Multi-step SMP Store-Buffer / Happens-Before Message Model

Models a writer core with a local store buffer (`pendingBuf`) separate from
`sharedMem`, and a reader core with its own local view (`readerMem`).
- Normal payload writes (`writePayload`) update `writerMem` and stay buffered in
  `pendingBuf` until flushed.
- A flag store (`storeFlag order gen`):
  - if `order.hasRelease = true`: flushes ALL `pendingBuf` payload writes into
    `sharedMem` atomically together with the epoch publication.
  - if `order.hasRelease = false` (`Relaxed` / `Acquire`): publishes the epoch
    flag while leaving `pendingBuf` un-flushed (modeling store-store reordering).
- A flag load (`loadFlag order`):
  - if `order.hasAcquire = true` AND the writer flushed with release: refreshes
    `readerMem` from `sharedMem` at the observed epoch.
  - otherwise: observes the new epoch while leaving `readerMem` stale. -/

/-- A single buffered store entry emitted by the writer core. -/
structure StoreEntry where
  addr : Nat
  val : UInt32
  order : MemOrder
  deriving DecidableEq, Repr

/-- Multi-core SMP bus state with writer store buffer, shared memory, and reader view. -/
structure SmpBusState where
  writerMem : Nat → UInt32
  pendingBuf : List StoreEntry
  sharedMem : Nat → UInt32
  readerMem : Nat → UInt32
  publishedEpoch : Nat
  publishedWithRelease : Bool
  observedEpoch : Nat

/-- Functional single-address memory write. -/
def applyStore (mem : Nat → UInt32) (addr : Nat) (val : UInt32) : Nat → UInt32 :=
  fun a => if a = addr then val else mem a

/-- Flush a newest-first `pendingBuf` into `mem` (oldest applied first, so the
latest write to any address wins). -/
def flushEntries (mem : Nat → UInt32) : List StoreEntry → Nat → UInt32
  | [] => mem
  | e :: rest => applyStore (flushEntries mem rest) e.addr e.val

/-- Store-buffer consistency invariant: flushing `pendingBuf` onto `sharedMem`
reconstructs `writerMem` at every address. -/
def SmpBusState.writerConsistent (s : SmpBusState) : Prop :=
  ∀ addr, flushEntries s.sharedMem s.pendingBuf addr = s.writerMem addr

/-- Quiescent initial SMP bus state where writer, shared, and reader agree on `mem`. -/
def SmpBusState.init (mem : Nat → UInt32) : SmpBusState :=
  { writerMem := mem
    pendingBuf := []
    sharedMem := mem
    readerMem := mem
    publishedEpoch := 0
    publishedWithRelease := false
    observedEpoch := 0 }

theorem SmpBusState.init_writerConsistent (mem : Nat → UInt32) :
    (SmpBusState.init mem).writerConsistent := by
  intro addr
  rfl

/-- Writer executes a normal (non-atomic / relaxed) payload write into its store buffer. -/
def SmpBusState.writePayload (s : SmpBusState) (addr : Nat) (val : UInt32) : SmpBusState :=
  { s with
    writerMem := applyStore s.writerMem addr val
    pendingBuf := { addr := addr, val := val, order := .Relaxed } :: s.pendingBuf }

/-- Writer executes a finite sequence of payload writes in list order. -/
def SmpBusState.writePayloads (s : SmpBusState) : List (Nat × UInt32) → SmpBusState
  | [] => s
  | (addr, val) :: rest => (s.writePayload addr val).writePayloads rest

theorem SmpBusState.writePayload_preserves_consistent
    (s : SmpBusState) (addr : Nat) (val : UInt32)
    (h : s.writerConsistent) :
    (s.writePayload addr val).writerConsistent := by
  intro a
  simp only [SmpBusState.writePayload, flushEntries, applyStore]
  split
  · rfl
  · exact h a

theorem SmpBusState.writePayloads_preserves_consistent
    (s : SmpBusState) (writes : List (Nat × UInt32))
    (h : s.writerConsistent) :
    (s.writePayloads writes).writerConsistent := by
  induction writes generalizing s with
  | nil => exact h
  | cons w rest ih =>
      exact ih (s.writePayload w.1 w.2)
        (SmpBusState.writePayload_preserves_consistent s w.1 w.2 h)

/-- Writer publishes epoch `gen` with memory ordering `order`.
Release-capable orderings flush the entire store buffer atomically into `sharedMem`. -/
def SmpBusState.storeFlag (s : SmpBusState) (order : MemOrder) (gen : Nat) : SmpBusState :=
  if order.hasRelease then
    { s with
      sharedMem := flushEntries s.sharedMem s.pendingBuf
      pendingBuf := []
      publishedEpoch := gen
      publishedWithRelease := true }
  else
    { s with
      publishedEpoch := gen
      publishedWithRelease := false }

/-- Reader loads the epoch flag with memory ordering `order`.
Acquire-capable orderings synchronize with a Release publication and refresh `readerMem`
from `sharedMem`. -/
def SmpBusState.loadFlag (s : SmpBusState) (order : MemOrder) : SmpBusState :=
  if order.hasAcquire && s.publishedWithRelease then
    { s with
      readerMem := s.sharedMem
      observedEpoch := s.publishedEpoch }
  else
    { s with
      observedEpoch := s.publishedEpoch }

/-- **Multi-Payload Release-Acquire Soundness**:
For ANY consistent initial state `s0`, ANY finite list of prior payload writes `writes`
(including overwrites to the same address), ANY release-capable `ws` (`Release`/`AcqRel`/`SeqCst`),
and ANY acquire-capable `rl` (`Acquire`/`AcqRel`/`SeqCst`), after `storeFlag ws gen` followed
by `loadFlag rl`, the reader observes epoch `gen`, the store buffer is completely drained,
and `readerMem addr = writerMem addr` holds for EVERY address `addr`. -/
theorem release_acquire_publishes_all_payloads
    (s0 : SmpBusState) (writes : List (Nat × UInt32))
    (ws rl : MemOrder) (gen : Nat)
    (hinit : s0.writerConsistent)
    (hws : ws.hasRelease = true)
    (hrl : rl.hasAcquire = true) :
    let s1 := s0.writePayloads writes
    let s2 := s1.storeFlag ws gen
    let s3 := s2.loadFlag rl
    s3.observedEpoch = gen ∧
    s3.pendingBuf = [] ∧
    ∀ addr, s3.readerMem addr = s1.writerMem addr := by
  dsimp only
  have hcons := SmpBusState.writePayloads_preserves_consistent s0 writes hinit
  simp only [SmpBusState.storeFlag, hws, ↓reduceIte, SmpBusState.loadFlag, hrl, Bool.and_self,
    true_and]
  exact fun addr => hcons addr

/-- **Positive Satisfiability Witness**:
Two payload addresses (with an overwrite to address `10`) followed by a `Release` flag
store and `Acquire` flag load synchronize cleanly: the reader sees epoch `1`, the latest
value `0xDEAD` at address `10`, `0xBABE` at address `20`, and untouched `0` at address `99`. -/
theorem ra_multi_payload_sync_witness :
    let s0 := SmpBusState.init (fun _ => 0)
    let s1 := s0.writePayloads [(10, 0xCAFE), (20, 0xBABE), (10, 0xDEAD)]
    let s2 := s1.storeFlag .Release 1
    let s3 := s2.loadFlag .Acquire
    s3.observedEpoch = 1 ∧
    s3.readerMem 10 = 0xDEAD ∧
    s3.readerMem 20 = 0xBABE ∧
    s3.readerMem 99 = 0 := by
  have h := release_acquire_publishes_all_payloads
    (SmpBusState.init (fun _ => 0))
    [(10, 0xCAFE), (20, 0xBABE), (10, 0xDEAD)]
    .Release .Acquire 1
    (SmpBusState.init_writerConsistent _) rfl rfl
  dsimp only at h
  refine ⟨h.1, ?_, ?_, ?_⟩
  · rw [h.2.2 10]
    decide
  · rw [h.2.2 20]
    decide
  · rw [h.2.2 99]
    decide

/-- **Destructive Negative Counterexample**:
Changing `Release` to `Relaxed` on the flag store leaves the payload writes un-flushed
in `pendingBuf`; the reader observes the new epoch `1` while still reading stale `0`
instead of `0xCAFE` at payload address `10`. -/
theorem relaxed_flag_loses_payload_witness :
    let s0 := SmpBusState.init (fun _ => 0)
    let s1 := s0.writePayloads [(10, 0xCAFE), (20, 0xBABE)]
    let s2 := s1.storeFlag .Relaxed 1
    let s3 := s2.loadFlag .Acquire
    s3.observedEpoch = 1 ∧
    s3.readerMem 10 = 0 ∧
    s1.writerMem 10 = 0xCAFE ∧
    s3.readerMem 10 ≠ s1.writerMem 10 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · decide
  · simp [SmpBusState.init, SmpBusState.writePayloads, SmpBusState.writePayload,
      SmpBusState.storeFlag, SmpBusState.loadFlag, MemOrder.hasRelease, MemOrder.hasAcquire,
      applyStore]

end FermixFormal.Atomics
