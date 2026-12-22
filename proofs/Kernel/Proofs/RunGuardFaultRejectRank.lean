import Kernel.Proofs.ScheduleRunParkChoice
import Kernel.Proofs.ScheduleRunWaitingLoad

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.FaultDispatch (Context)
open SlotModel.Schedule (stateWord LoadSite)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a y z g : PlatformState} {j t m n : Nat} {v : Fin 16}

def RejectNext (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b x : PlatformState) : Resume.Post := fun t z =>
  ParkNext w e sig b x 16 t z ∨
    ∃ v j a, alive z < alive x ∧ WaitingLoadAt w e sig b 0x2071d0 v 13 j a t z

theorem RejectNext.loaded (le : alive a < alive x)
    (out : WaitingLoadAt w e sig b 0x2071d0 v 13 j a t z) :
    RejectNext w e sig b x t z :=
  .inr ⟨v,j,a,Nat.lt_of_le_of_lt out.1.liveBound le,out⟩

theorem rejectEarlier (lt : alive z < alive x) (out : ParkNext w e sig b z 16 t y) :
    ParkNext w e sig b x 16 t y :=
  ParkNext.earlier out (Nat.le_of_lt lt)

end Kernel.Proofs.Direct.RunGuardCold
