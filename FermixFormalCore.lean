import FermixFormal.Types
import FermixFormal.MVS
import FermixFormal.E2AnfExclusivity
import FermixFormal.Interval
import FermixFormal.Capabilities
import FermixFormal.CapAttenuation
import FermixFormal.CapGraph
import FermixFormal.Projection
import FermixFormal.Generics
import FermixFormal.ResilientABI
import FermixFormal.PwtMonotonicPrefix
import FermixFormal.ResilientGenericStride
import FermixFormal.EmitLean
import FermixFormal.CapKernelBridge
import FermixFormal.Atomics
import FermixFormal.Closures
import FermixFormal.OsKernel
import FermixFormal.PackageDeps
import FermixFormal.FCoreBCE
import FermixFormal.VerifiedLowering
import FermixFormal.TranslationValidator
import FermixFormal.VerifiedDropBceLowering
import FermixFormal.DynamicCursorBce
import FermixFormal.CfgDataflow
import FermixFormal.CoreIrLowering
import FermixFormal.C23Refinement
import FermixFormal.FlattenAudit
import FermixFormal.BorrowSlice
import FermixFormal.SourceCrossCheck
import FermixFormal.BackendTV
import FermixFormal.FCoreV2
import FermixFormal.SimdVec
import FermixFormal.FCoreV2Lowering
import FermixFormal.FCoreV2C23Bridge
import FermixFormal.VerifiedPipeline
import FermixFormal.FCoreV2PureExprAnf
import FermixFormal.FCoreV2ControlExprAndCast
import FermixFormal.FCoreV2TrappingAndShortCircuit
import FermixFormal.NativeX86Lowering
import FermixFormal.AbiLayoutCore
import FermixFormal.AbiClassifier
import FermixFormal.X86IsaSubset
import FermixFormal.Elf64Wx
import FermixFormal.SimdPow2TailEquiv
import FermixFormal.VlaSimd
import FermixFormal.WheelInvariants
import FermixFormal.DagArena
import FermixFormal.Basic

/-!
# `FermixFormalCore` — Zero-axiom core entry point

Imports all verified Core-Fermix memory-safety formalization modules.
Every `FermixFormal/*.lean` module must be import-reachable from this file
(mechanically enforced by `scripts/verify_ssot.py`).
-/
