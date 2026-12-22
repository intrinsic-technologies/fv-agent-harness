import Kernel.Proofs.SysTransitionRetryControl
import Kernel.Proofs.ScheduleRunRoundDrive
import Kernel.Proofs.NanoTimePickDriver
import Kernel.Proofs.UserFaultCheckedResume

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.Schedule (RoundEntry scanFirst roundCost OutsideScan Tried)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000
set_option pp.structureInstances false

theorem journalAvoid {n : Nat} {x : View} {Q : View → Prop}
    (h : Registry.PC.Journal.Cert n x Q) :
    LoaderBoundary.AvoidCert Registry.PC.Journal.kept SlotModel.Site n x Q := by
  induction h with
  | done ok => exact .done ok
  | issue site ip g safe _ ih => exact .issue site.original.site ip g safe ih

theorem boot_outside {p : Addr} (hp : BootPT.area p) : OutsideScan p := by
  refine ⟨Direct.Inputs.tables hp,fun hit => ?_⟩
  unfold BootPT.area at hp
  unfold Window at hit
  omega

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
