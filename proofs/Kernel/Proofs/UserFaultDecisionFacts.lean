import Kernel.Proofs.AssemblySliceFaultDecision

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (ControlStep)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (CleanupStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z c : PlatformState} {k t l cost total : Nat} {i : Fin 16} {P : Addr → Prop}

theorem controlCleanup {j m : Nat} {a d : PlatformState}
    (path : Span e sig (ControlStep P w e sig) j a m d) :
    Span e sig (CleanupStep w e sig) j a m d :=
  path.map fun _ _ _ _ _ s => CleanupStep.trap s.1.1

theorem FaultPick.scheduler (h : FaultPick w e sig b k x y i cost t z) :
    UserAccess.OrdinaryData z.cpu ∧ UserRun.Prior sig t z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,after,_⟩ := h.history
  exact ⟨after.sched.fields.data,after.sched.history.prior⟩

theorem FaultRound.facts (h : FaultRound w e sig b k x y i total l c) :
    UserAccess.OrdinaryData c.cpu ∧ UserRun.Prior sig l c := by
  obtain ⟨_,_,_,pick,_,span,_,_,data,_,_⟩ := h.history
  obtain ⟨ord,pr⟩ := pick.scheduler
  exact ⟨data.ordinary ord,CleanupStep.priorBlock (controlCleanup span) pr⟩

theorem FaultDecision.facts (h : FaultDecision w e sig b k x y i total l c) :
    UserAccess.OrdinaryData c.cpu ∧ UserRun.Prior sig l c := by
  obtain ⟨_,_,_,_,round,_,span,_,_⟩ := h.history
  obtain ⟨ord,pr⟩ := round.facts
  have path := controlCleanup span
  exact ⟨(CleanupStep.dataBlock path).ordinary ord,CleanupStep.priorBlock path pr⟩

end Kernel.Proofs.Direct.RunGuardCold
