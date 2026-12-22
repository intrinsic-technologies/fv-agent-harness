import Kernel.Proofs.RunGuardFaultRejectRank
import Kernel.Proofs.ScheduleRunParkPhysical
import Kernel.Proofs.RunGuardFaultRejectDecision

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick Costed StrongTick StrongCosted)
open SlotModel.Schedule (stateWord LoadSite)
open SlotModel.SysTransition (AtBadExit badExitCost)
open SlotModel.FaultDispatch (RestorePoint Context)
open SlotModel.FaultDispatch.PrepCleanup (RichStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x f g a c : PlatformState} {v : Fin 16} {ret : Addr} {k l m : Nat} {o : StepObs}

theorem RejectDecisionTick.strong (hit : RejectDecisionTick w e sig b g v k a c o) :
    StrongTick w e sig b k a c o := by
  rcases hit with reap | root
  · exact reap.strong
  exact ⟨parkRootRest root,parkRootPaired root⟩

end Kernel.Proofs.Direct.RunGuardCold
