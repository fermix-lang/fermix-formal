import FermixFormal.Types

/-!
# `FermixFormal.MVS` — Law of Exclusivity, flow-sensitive `sink` ownership, and LIFO `Drop`

Proves:
1. Full MVS Law of Exclusivity (`inout × inout` and `inout × let` non-aliasing, SPEC §3.1, `E1003`).
2. Flow-sensitive `sink` ownership soundness with loop-invariant fixpoint (SPEC §3.1, `E1002`).
3. Deterministic LIFO `Drop` safety (no double-free and complete reclamation, ADR-01).
4. Concrete historical regression witnesses for earlier Stage-1 checker gaps (`checker.fmx:459-535`
   and `959-980`). On `fermix-lang/fermix` `origin/main`, Stage-1 (`checker_types.fmx:393`) has
   closed the `inout × read` overlap gap; the theorems remain permanently as regression witnesses
   (see Doc Tavern Discussion `#430`).
-/

namespace FermixFormal.MVS

/-! ## Part 1: Law of Exclusivity & Path Disjointness (`E1003`) -/

/-- A memory projection path `root.f1.f2...` rooted at a local variable. -/
structure Place where
  root : VarId
  fields : List FieldId
  deriving DecidableEq, Repr, BEq

/-- `p` is a prefix of `q` iff they share the same root and `p.fields` is a prefix of `q.fields`. -/
def Place.isPrefix (p q : Place) : Bool :=
  p.root == q.root && p.fields.isPrefixOf q.fields

/-- Two places overlap (alias) iff one is a prefix of the other. -/
def Place.overlaps (p q : Place) : Bool :=
  p.isPrefix q || q.isPrefix p

/-- A call-site argument annotated with passing mode and projected place. -/
structure CallArg where
  mode : ParamMode
  place : Place
  deriving DecidableEq, Repr

/-- Full MVS Law of Exclusivity: any `inout` argument is disjoint from every other argument. -/
def CallArgsExclusive (args : List CallArg) : Prop :=
  ∀ i j (hi : i < args.length) (hj : j < args.length),
    i ≠ j →
    (args[i].mode = .inoutMode ∨ args[j].mode = .inoutMode) →
    Place.overlaps args[i].place args[j].place = false

/-- Weak check comparing only `inout × inout` (mirrors the historical Stage-1 check at
`checker.fmx:459-535`; `fermix-lang/fermix` `origin/main` Stage-1 `checker_types.fmx:393` has
since closed the `inout × read` overlap gap, see Doc Tavern Discussion `#430`). -/
def Stage1InoutOnlyCheck (args : List CallArg) : Prop :=
  ∀ i j (hi : i < args.length) (hj : j < args.length),
    i ≠ j →
    (args[i].mode = .inoutMode ∧ args[j].mode = .inoutMode) →
    Place.overlaps args[i].place args[j].place = false

theorem Place.overlaps_symm (p q : Place) : p.overlaps q = q.overlaps p := by
  simp [Place.overlaps, Bool.or_comm]

theorem Place.disjoint_diff_first_field {r f1 f2 : Nat} {fs1 fs2 : List FieldId}
    (h : f1 ≠ f2) :
    Place.overlaps ⟨r, f1 :: fs1⟩ ⟨r, f2 :: fs2⟩ = false := by
  simp [Place.overlaps, Place.isPrefix, List.isPrefixOf, h, Ne.symm h]

/-- Full exclusivity forbids any aliasing between an `inout` argument and any other argument. -/
theorem exclusivity_forbids_rw_and_ww_alias {args : List CallArg}
    (hex : CallArgsExclusive args)
    {i j : Nat} {hi : i < args.length} {hj : j < args.length}
    (hne : i ≠ j) (hov : Place.overlaps args[i].place args[j].place = true) :
    args[i].mode ≠ .inoutMode ∧ args[j].mode ≠ .inoutMode := by
  constructor
  · intro hm
    have hfalse := hex i j hi hj hne (Or.inl hm)
    grind
  · intro hm
    have hfalse := hex i j hi hj hne (Or.inr hm)
    grind

/-- Historical regression witness for earlier Stage-1 Gap #1: `f(inout x, x)` passes
`Stage1InoutOnlyCheck` but violates MVS. Closed on `fermix-lang/fermix` `origin/main` Stage-1
(`checker_types.fmx:393`); retained permanently as a regression witness (Doc Tavern Discussion `#430`). -/
theorem stage1_inout_only_misses_rw_alias :
    let x : Place := ⟨0, []⟩
    let args : List CallArg := [⟨.inoutMode, x⟩, ⟨.letMode, x⟩]
    Stage1InoutOnlyCheck args ∧ ¬ CallArgsExclusive args := by
  refine ⟨?_, ?_⟩
  · intro i j hi hj hne ⟨hm1, hm2⟩
    simp only [List.length_cons, List.length_nil] at hi hj
    have hi2 : i = 0 ∨ i = 1 := by omega
    have hj2 : j = 0 ∨ j = 1 := by omega
    rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl <;> simp_all
  · intro hex
    have h := hex 0 1 (by decide) (by decide) (by decide) (Or.inl rfl)
    simp [Place.overlaps, Place.isPrefix] at h

/-! ## Part 2: Flow-Sensitive `sink` Move Tracking & Loop Fixpoint Soundness (`E1002`) -/

inductive MoveState where
  | live
  | moved
  | maybeMoved
  deriving DecidableEq, Repr, BEq

def MoveState.join : MoveState → MoveState → MoveState
  | .live, .live => .live
  | .moved, .moved => .moved
  | _, _ => .maybeMoved

def MoveState.le : MoveState → MoveState → Prop
  | .live, .live => True
  | .moved, .moved => True
  | _, .maybeMoved => True
  | _, _ => False

abbrev MoveEnv := VarId → MoveState

def MoveEnv.set (env : MoveEnv) (x : VarId) (s : MoveState) : MoveEnv :=
  fun y => if y = x then s else env y

def MoveEnv.join (e1 e2 : MoveEnv) : MoveEnv :=
  fun x => (e1 x).join (e2 x)

def MoveEnv.le (e1 e2 : MoveEnv) : Prop :=
  ∀ x, (e1 x).le (e2 x)

abbrev Store := VarId → Option Int

def Store.set (σ : Store) (x : VarId) (v : Option Int) : Store :=
  fun y => if y = x then v else σ y

def Matches (env : MoveEnv) (σ : Store) : Prop :=
  (∀ x, env x = .live → (σ x).isSome = true) ∧
  (∀ x, env x = .moved → σ x = none)

theorem Matches.mono {e1 e2 : MoveEnv} {σ : Store}
    (hle : MoveEnv.le e1 e2) (hm : Matches e1 σ) : Matches e2 σ := by
  refine ⟨?_, ?_⟩
  · intro x hx
    have h := hle x
    cases h1 : e1 x <;> simp [h1, hx, MoveState.le] at h
    exact hm.1 x h1
  · intro x hx
    have h := hle x
    cases h1 : e1 x <;> simp [h1, hx, MoveState.le] at h
    exact hm.2 x h1

theorem Matches.join_left {e1 e2 : MoveEnv} {σ : Store} (hm : Matches e1 σ) :
    Matches (MoveEnv.join e1 e2) σ :=
  hm.mono (fun x => by simp only [MoveEnv.join]; cases e1 x <;> cases e2 x <;> trivial)

theorem Matches.join_right {e1 e2 : MoveEnv} {σ : Store} (hm : Matches e2 σ) :
    Matches (MoveEnv.join e1 e2) σ :=
  hm.mono (fun x => by simp only [MoveEnv.join]; cases e1 x <;> cases e2 x <;> trivial)

inductive Stmt where
  | skip
  | read (x : VarId)
  | assign (x : VarId) (v : Int)
  | sinkMove (x : VarId)
  | seq (s1 s2 : Stmt)
  | ite (s1 s2 : Stmt)
  | whileLoop (body : Stmt)
  deriving Repr

inductive SafetyError where
  | useAfterMove (x : VarId)
  | doubleFree (x : VarId)
  deriving DecidableEq, Repr

inductive ExecResult where
  | ok (σ : Store)
  | timeout
  | err (e : SafetyError)

def evalStmt : Nat → (Nat → Bool) → Store → Stmt → ExecResult
  | 0, _, _, _ => .timeout
  | _ + 1, _, σ, .skip => .ok σ
  | _ + 1, _, σ, .read x =>
      match σ x with
      | some _ => .ok σ
      | none => .err (.useAfterMove x)
  | _ + 1, _, σ, .assign x v => .ok (σ.set x (some v))
  | _ + 1, _, σ, .sinkMove x =>
      match σ x with
      | some _ => .ok (σ.set x none)
      | none => .err (.useAfterMove x)
  | k + 1, orb, σ, .seq s1 s2 =>
      match evalStmt k (fun n => orb (2 * n)) σ s1 with
      | .ok σ1 => evalStmt k (fun n => orb (2 * n + 1)) σ1 s2
      | .timeout => .timeout
      | .err e => .err e
  | k + 1, orb, σ, .ite s1 s2 =>
      if orb 0 then
        evalStmt k (fun n => orb (n + 1)) σ s1
      else
        evalStmt k (fun n => orb (n + 1)) σ s2
  | k + 1, orb, σ, .whileLoop body =>
      if orb 0 then
        match evalStmt k (fun n => orb (2 * n + 1)) σ body with
        | .ok σ1 => evalStmt k (fun n => orb (2 * n + 2)) σ1 (.whileLoop body)
        | .timeout => .timeout
        | .err e => .err e
      else
        .ok σ

/-- Sound flow-sensitive ownership typing judgment with loop-invariant fixpoint. -/
inductive CheckStmt : MoveEnv → Stmt → MoveEnv → Prop where
  | skip (env : MoveEnv) :
      CheckStmt env .skip env
  | read {env : MoveEnv} {x : VarId} :
      env x = .live →
      CheckStmt env (.read x) env
  | assign (env : MoveEnv) (x : VarId) (v : Int) :
      CheckStmt env (.assign x v) (env.set x .live)
  | sinkMove {env : MoveEnv} {x : VarId} :
      env x = .live →
      CheckStmt env (.sinkMove x) (env.set x .moved)
  | seq {env env1 env2 : MoveEnv} {s1 s2 : Stmt} :
      CheckStmt env s1 env1 →
      CheckStmt env1 s2 env2 →
      CheckStmt env (.seq s1 s2) env2
  | ite {env env1 env2 : MoveEnv} {s1 s2 : Stmt} :
      CheckStmt env s1 env1 →
      CheckStmt env s2 env2 →
      CheckStmt env (.ite s1 s2) (MoveEnv.join env1 env2)
  | whileLoop {env envBody : MoveEnv} {body : Stmt} :
      CheckStmt env body envBody →
      MoveEnv.le envBody env →
      CheckStmt env (.whileLoop body) env

/-- Soundness of flow-sensitive `sink` checking: zero use-after-move for all executions. -/
theorem sink_flow_soundness {s : Stmt} {env env' : MoveEnv}
    (hchk : CheckStmt env s env') :
    ∀ k orb σ, Matches env σ →
      match evalStmt k orb σ s with
      | .ok σ' => Matches env' σ'
      | .timeout => True
      | .err _ => False := by
  intro k
  induction k generalizing s env env' with
  | zero =>
      intro orb σ _
      simp [evalStmt]
  | succ k ih =>
      intro orb σ hm
      cases hchk with
      | skip =>
          simpa [evalStmt] using hm
      | @read _ x hx =>
          have hsome := hm.1 x hx
          cases hσ : σ x with
          | none => simp [hσ] at hsome
          | some _ => simp only [evalStmt, hσ]; exact hm
      | assign _ x v =>
          simp only [evalStmt]
          refine ⟨?_, ?_⟩
          · intro y hy
            by_cases hxy : y = x
            · subst hxy; simp [Store.set]
            · simp [MoveEnv.set, hxy] at hy
              simpa [Store.set, hxy] using hm.1 y hy
          · intro y hy
            by_cases hxy : y = x
            · subst hxy; simp [MoveEnv.set] at hy
            · simp [MoveEnv.set, hxy] at hy
              simpa [Store.set, hxy] using hm.2 y hy
      | @sinkMove _ x hx =>
          have hsome := hm.1 x hx
          cases hσ : σ x with
          | none => simp [hσ] at hsome
          | some _ =>
              simp only [evalStmt, hσ]
              refine ⟨?_, ?_⟩
              · intro y hy
                by_cases hxy : y = x
                · subst hxy; simp [MoveEnv.set] at hy
                · simp [MoveEnv.set, hxy] at hy
                  simpa [Store.set, hxy] using hm.1 y hy
              · intro y hy
                by_cases hxy : y = x
                · subst hxy; simp [Store.set]
                · simp [MoveEnv.set, hxy] at hy
                  simpa [Store.set, hxy] using hm.2 y hy
      | @seq _ _ _ s1 s2 h1 h2 =>
          simp only [evalStmt]
          have r1 := ih h1 (fun n => orb (2 * n)) σ hm
          cases he1 : evalStmt k (fun n => orb (2 * n)) σ s1 with
          | timeout => trivial
          | err e => simp [he1] at r1
          | ok σ1 =>
              simp [he1] at r1
              exact ih h2 (fun n => orb (2 * n + 1)) σ1 r1
      | @ite _ _ _ s1 s2 h1 h2 =>
          simp only [evalStmt]
          cases h0 : orb 0 with
          | true =>
              simp only [↓reduceIte]
              have r1 := ih h1 (fun n => orb (n + 1)) σ hm
              cases he1 : evalStmt k (fun n => orb (n + 1)) σ s1 with
              | timeout => trivial
              | err e => simp [he1] at r1
              | ok σ1 =>
                  simp [he1] at r1
                  exact r1.join_left
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have r2 := ih h2 (fun n => orb (n + 1)) σ hm
              cases he2 : evalStmt k (fun n => orb (n + 1)) σ s2 with
              | timeout => trivial
              | err e => simp [he2] at r2
              | ok σ2 =>
                  simp [he2] at r2
                  exact r2.join_right
      | @whileLoop env envBody body hbody hinv =>
          simp only [evalStmt]
          cases h0 : orb 0 with
          | true =>
              simp only [↓reduceIte]
              have rb := ih hbody (fun n => orb (2 * n + 1)) σ hm
              cases heb : evalStmt k (fun n => orb (2 * n + 1)) σ body with
              | timeout => trivial
              | err e => simp [heb] at rb
              | ok σ1 =>
                  simp [heb] at rb
                  exact ih (CheckStmt.whileLoop hbody hinv) (fun n => orb (2 * n + 2)) σ1 (rb.mono hinv)
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact hm

/-- Historical regression witness for earlier Stage-1 Gap #2 (`checker.fmx:959-980`): moving an
outer variable in `while`. Retained permanently as a regression witness (Doc Tavern Discussion `#430`). -/
theorem single_pass_while_unsound_witness :
    let env0 : MoveEnv := fun _ => .live
    let σ0 : Store := fun _ => some 42
    let loopStmt : Stmt := .whileLoop (.sinkMove 0)
    (evalStmt 5 (fun _ => true) σ0 loopStmt = .err (.useAfterMove 0)) ∧
    (¬ ∃ env', CheckStmt env0 loopStmt env') := by
  refine ⟨rfl, ?_⟩
  rintro ⟨env', hchk⟩
  cases hchk with
  | whileLoop hbody hinv =>
      cases hbody with
      | sinkMove hx =>
          have h0 := hinv 0
          simp [MoveEnv.set, MoveState.le] at h0

/-! ## Part 3: Deterministic LIFO `Drop` Soundness (ADR-01) -/

def runLifoDrops (env : MoveEnv) (σ : Store) : List VarId → Except SafetyError Store
  | [] => .ok σ
  | x :: xs =>
      match env x with
      | .moved => runLifoDrops env σ xs
      | .live =>
          match σ x with
          | some _ => runLifoDrops env (σ.set x none) xs
          | none => .error (.doubleFree x)
      | .maybeMoved =>
          match σ x with
          | some _ => runLifoDrops env (σ.set x none) xs
          | none => runLifoDrops env σ xs

/-- LIFO `Drop` over distinct locals never double-frees and reclaims every local binding. -/
theorem lifo_drop_sound {env : MoveEnv} {locals : List VarId}
    (hnodup : locals.Nodup) :
    ∀ {σ : Store}, Matches env σ →
      ∃ σ', runLifoDrops env σ locals = .ok σ' ∧
            (∀ x ∈ locals, σ' x = none) ∧
            (∀ x ∉ locals, σ' x = σ x) := by
  induction locals generalizing env with
  | nil =>
      intro σ _
      exact ⟨σ, rfl, by simp, fun _ _ => rfl⟩
  | cons x xs ih =>
      intro σ hm
      rw [List.nodup_cons] at hnodup
      obtain ⟨hxNotIn, hxsNodup⟩ := hnodup
      have hStep : ∃ σ1,
          runLifoDrops env σ (x :: xs) = runLifoDrops env σ1 xs ∧
          σ1 x = none ∧
          (∀ y, y ≠ x → σ1 y = σ y) := by
        cases hex : env x with
        | moved =>
            exact ⟨σ, by simp [runLifoDrops, hex], hm.2 x hex, fun _ _ => rfl⟩
        | live =>
            have hsome := hm.1 x hex
            cases hσx : σ x with
            | none => simp [hσx] at hsome
            | some _ =>
                exact ⟨σ.set x none, by simp [runLifoDrops, hex, hσx],
                  by simp [Store.set], fun y hy => by simp [Store.set, hy]⟩
        | maybeMoved =>
            cases hσx : σ x with
            | none =>
                exact ⟨σ, by simp [runLifoDrops, hex, hσx], hσx, fun _ _ => rfl⟩
            | some _ =>
                exact ⟨σ.set x none, by simp [runLifoDrops, hex, hσx],
                  by simp [Store.set], fun y hy => by simp [Store.set, hy]⟩
      obtain ⟨σ1, hEq, hσ1x, hσ1other⟩ := hStep
      have hm1 : Matches (env.set x .moved) σ1 := by
        refine ⟨?_, ?_⟩
        · intro y hy
          by_cases hxy : y = x
          · subst hxy; simp [MoveEnv.set] at hy
          · simp [MoveEnv.set, hxy] at hy
            rw [hσ1other y hxy]; exact hm.1 y hy
        · intro y hy
          by_cases hxy : y = x
          · subst hxy; exact hσ1x
          · simp [MoveEnv.set, hxy] at hy
            rw [hσ1other y hxy]; exact hm.2 y hy
      have hRunEq : ∀ l : List VarId, x ∉ l → ∀ st,
          runLifoDrops env st l = runLifoDrops (env.set x .moved) st l := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons y ys ihl =>
            intro hnotin st
            have hne : y ≠ x := fun h => hnotin (by simp [h])
            have hnotin' : x ∉ ys := fun h => hnotin (by simp [h])
            simp only [runLifoDrops, MoveEnv.set, hne, ↓reduceIte]
            cases env y <;> cases st y <;> simp [ihl hnotin']
      obtain ⟨σ', hOk, hAllNone, hOther⟩ := ih hxsNodup hm1
      refine ⟨σ', ?_, ?_, ?_⟩
      · simpa [hEq, hRunEq xs hxNotIn σ1] using hOk
      · intro y hy
        rcases List.mem_cons.mp hy with hxy | hmem
        · rw [hxy, hOther x hxNotIn, hσ1x]
        · exact hAllNone y hmem
      · intro y hnotin
        have hne : y ≠ x := fun h => hnotin (by simp [h])
        have hnotin' : y ∉ xs := fun h => hnotin (by simp [h])
        rw [hOther y hnotin', hσ1other y hne]

/-! ## Part 4: Concrete Heap Semantics for Law of Exclusivity (Batch-2 `P0-7`, `#139` Upgrade) -/

/-- Concrete byte/word heap address and integer cell value. -/
abbrev HeapAddr := Nat
abbrev HeapVal := Int
abbrev ConcreteHeap := HeapAddr → HeapVal

/-- Address layout assigning each projected `Place` to a concrete `HeapAddr`. -/
abbrev PlaceLayout := Place → HeapAddr

/-- A concrete heap layout separates all non-overlapping places onto distinct addresses. -/
def LayoutSeparatesDisjoint (layout : PlaceLayout) : Prop :=
  ∀ p q : Place, Place.overlaps p q = false → layout p ≠ layout q

/-- Single concrete heap update at address `a`. -/
def writeHeapAddr (h : ConcreteHeap) (a : HeapAddr) (v : HeapVal) : ConcreteHeap :=
  fun x => if x = a then v else h x

/-- **Batch-2 `P0-7`** (`#139` upgrade): upgrades `exclusivity_forbids_rw_and_ww_alias` to
concrete heap address semantics (`HeapAddr → HeapVal`). -/
theorem stmt_mvs_exclusivity_heap_semantics_sound
    (args : List CallArg) (layout : PlaceLayout) (h : ConcreteHeap) (v : HeapVal)
    (i j : Nat) (hi : i < args.length) (hj : j < args.length) :
    CallArgsExclusive args →
    LayoutSeparatesDisjoint layout →
    i ≠ j →
    (args[i].mode = .inoutMode ∨ args[j].mode = .inoutMode) →
    let ai := layout args[i].place
    let aj := layout args[j].place
    ai ≠ aj ∧
    writeHeapAddr h ai v aj = h aj ∧
    writeHeapAddr h ai v ai = v := by
  intro hex hsep hne hmode
  have hdisj : Place.overlaps args[i].place args[j].place = false :=
    hex i j hi hj hne hmode
  have haddr_ne : layout args[i].place ≠ layout args[j].place :=
    hsep args[i].place args[j].place hdisj
  have hrev_ne : layout args[j].place ≠ layout args[i].place := Ne.symm haddr_ne
  exact ⟨haddr_ne, by simp [writeHeapAddr, hrev_ne], by simp [writeHeapAddr]⟩

/-- **Batch-2 `P0-7` positive witness**: valid disjoint `in`/`inout` call sequence on a
concrete heap layout with non-interfering updates. -/
theorem stmt_mvs_exclusivity_heap_semantics_pos_witness :
    ∃ (args : List CallArg) (layout : PlaceLayout) (h : ConcreteHeap) (v : HeapVal),
      CallArgsExclusive args ∧
      LayoutSeparatesDisjoint layout ∧
      args.length = 2 ∧
      (∃ (h0 : 0 < args.length) (h1 : 1 < args.length),
        layout args[0].place ≠ layout args[1].place ∧
        writeHeapAddr h (layout args[0].place) v (layout args[1].place) =
          h (layout args[1].place)) := by
  let p0 : Place := ⟨0, []⟩
  let p1 : Place := ⟨1, []⟩
  let args : List CallArg := [⟨.inoutMode, p0⟩, ⟨.letMode, p1⟩]
  let pairEnc : Nat → Nat → Nat := fun a b => (a + b) * (a + b + 1) + 2 * b
  let encList : List FieldId → Nat := List.foldr (fun x acc => pairEnc (x + 1) acc + 1) 0
  let layout : PlaceLayout := fun p => pairEnc p.root (encList p.fields)
  let h : ConcreteHeap := fun _ => 10
  have hpairInj : ∀ a1 b1 a2 b2, pairEnc a1 b1 = pairEnc a2 b2 → a1 = a2 ∧ b1 = b2 := by
    intro a1 b1 a2 b2 heq
    have htri : ∀ x y, (x + y) * (x + y + 1) ≤ pairEnc x y ∧
        pairEnc x y < (x + y + 1) * (x + y + 2) := by
      intro x y
      simp only [pairEnc]
      have hexp : (x + y + 1) * (x + y + 2) = (x + y) * (x + y + 1) + 2 * (x + y + 1) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      omega
    have hsum : a1 + b1 = a2 + b2 := by
      rcases Nat.lt_trichotomy (a1 + b1) (a2 + b2) with hlt | hEq | hgt
      · have hle : a1 + b1 + 1 ≤ a2 + b2 := hlt
        have hstep : (a1 + b1 + 1) * (a1 + b1 + 2) ≤ (a2 + b2) * (a2 + b2 + 1) :=
          Nat.mul_le_mul hle (Nat.succ_le_succ hle)
        have h1 := (htri a1 b1).2
        have h2 := (htri a2 b2).1
        omega
      · exact hEq
      · have hle : a2 + b2 + 1 ≤ a1 + b1 := hgt
        have hstep : (a2 + b2 + 1) * (a2 + b2 + 2) ≤ (a1 + b1) * (a1 + b1 + 1) :=
          Nat.mul_le_mul hle (Nat.succ_le_succ hle)
        have h1 := (htri a2 b2).2
        have h2 := (htri a1 b1).1
        omega
    simp only [pairEnc, hsum] at heq
    have hb : b1 = b2 := by omega
    exact ⟨by omega, hb⟩
  have hencListInj : ∀ xs ys, encList xs = encList ys → xs = ys := by
    intro xs
    induction xs with
    | nil =>
      intro ys hy
      cases ys with
      | nil => rfl
      | cons y ys' => simp [encList] at hy
    | cons x xs' ih =>
      intro ys hy
      cases ys with
      | nil => simp [encList] at hy
      | cons y ys' =>
        have hpe : pairEnc (x + 1) (encList xs') = pairEnc (y + 1) (encList ys') :=
          Nat.succ.inj (by simpa [encList] using hy)
        obtain ⟨hx, hxs⟩ := hpairInj _ _ _ _ hpe
        have hx' : x = y := Nat.succ.inj hx
        rw [hx', ih ys' hxs]
  have hex : CallArgsExclusive args := by
    intro i j hi hj hne _
    simp only [args, List.length_cons, List.length_nil] at hi hj
    have hi2 : i = 0 ∨ i = 1 := by omega
    have hj2 : j = 0 ∨ j = 1 := by omega
    rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl
    · exact absurd rfl hne
    · simp [args, p0, p1, Place.overlaps, Place.isPrefix]
    · simp [args, p0, p1, Place.overlaps, Place.isPrefix]
    · exact absurd rfl hne
  have hsep : LayoutSeparatesDisjoint layout := by
    intro p q hdisj heq
    obtain ⟨hr, hfl⟩ := hpairInj p.root (encList p.fields) q.root (encList q.fields) heq
    have hfs : p.fields = q.fields := hencListInj p.fields q.fields hfl
    have hpq : p = q := by
      cases p; cases q; simp_all
    subst hpq
    simp [Place.overlaps, Place.isPrefix] at hdisj
    have hself : ∀ l : List FieldId, l.isPrefixOf l = true := by
      intro l; induction l with
      | nil => rfl
      | cons _ tl ih => simp [List.isPrefixOf, ih]
    rw [hself p.fields] at hdisj
    cases hdisj
  have h0 : 0 < args.length := by decide
  have h1 : 1 < args.length := by decide
  have hsound := stmt_mvs_exclusivity_heap_semantics_sound args layout h 99 0 1 h0 h1 hex hsep
    (by decide) (Or.inl rfl)
  exact ⟨args, layout, h, 99, hex, hsep, rfl, h0, h1, hsound.1, hsound.2.1⟩

/-- **Batch-2 `P0-7` negative witness**: dual `inout` aliases to the same concrete address
yield an observable dirty overwrite. -/
theorem stmt_mvs_exclusivity_heap_semantics_neg_witness :
    ∃ (p : Place) (layout : PlaceLayout) (h : ConcreteHeap) (v1 v2 : HeapVal),
      let args : List CallArg := [⟨.inoutMode, p⟩, ⟨.inoutMode, p⟩]
      ¬ CallArgsExclusive args ∧
      v1 ≠ v2 ∧
      writeHeapAddr (writeHeapAddr h (layout p) v1) (layout p) v2 (layout p) ≠ v1 := by
  refine ⟨⟨0, []⟩, fun _ => 0, fun _ => 0, 1, 2, ?_, by decide, by decide⟩
  intro hex
  have hbad := hex 0 1 (by decide) (by decide) (by decide) (Or.inl rfl)
  simp [Place.overlaps, Place.isPrefix] at hbad

end FermixFormal.MVS
