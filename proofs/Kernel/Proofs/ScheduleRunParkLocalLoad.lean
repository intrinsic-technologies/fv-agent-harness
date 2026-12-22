import Kernel.Proofs.ScheduleRunParkLocalAdvance

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (ServiceCut ServiceParent ServiceWait VisitInvariant AtCut PhysicalTick PhysicalPlan)
open SlotModel.Schedule (roundSlot stateWord)
open SlotModel.SysTransition (procWord SavedFrame)
open ProcessRun (field field_load lm RoleBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 490000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a z : PlatformState} {u dest : Option (Fin 16)} {ret nr : Addr}
  {start k j l m first n : Nat} {idle flag : Bool} {v : Fin 16} {V : Resume.Post}

open NetRun.DenialVisit (AnswerFrom)
open SlotModel.Schedule (LoadSite AtPop)
open SlotModel.SysTransition (slotNum)
variable {base : PlatformState}

def ParkLocalNext (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b x : PlatformState) (k n : Nat) : Resume.Post := fun l y =>
  (ParkNext w e sig b x n l y ∧ AnswerFrom (traceWith e sig b) k l y) ∧
    ParkLocal (traceWith e sig b) l y

end Kernel.Proofs.Direct.RunGuardCold
