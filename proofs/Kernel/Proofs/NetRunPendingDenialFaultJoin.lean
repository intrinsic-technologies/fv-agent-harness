import Kernel.Proofs.NetRunPendingDenialFaultAnswer
import Kernel.Proofs.RunGuardFaultWaiting
import Kernel.Proofs.RoleLoaderFaultFreshStrong
import Kernel.Proofs.UserFaultReentrySaved

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (StrongTick StrongCosted)
open SlotModel.Schedule (stateWord LoadSite modeAddr)
open SlotModel.SysTransition (CanResume AtBadExit badExitCost)
open SlotModel.FaultDispatch (RestorePoint Context)
open SlotModel.FaultDispatch.PrepCleanup (RichStep)
open NetRun.DenialVisit (AnswerFrom Waiting Answer installWaiting savedAnswer freshAnswer)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b z f g : PlatformState} {v : Fin 16} {ret : Addr} {q l m : Nat}

abbrev FaultAnswer (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b z : PlatformState) (q : Nat) : Resume.Post := fun l y =>
  ParkNext w e sig b z 16 l y ∧ AnswerFrom (traceWith e sig b) q l y

end Kernel.Proofs.Direct.RunGuardCold
