import Kernel.Proofs.DmaRunDual
import Kernel.Proofs.NanoTimePickDriver

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun.Dual
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open ProcessRun (field field_load fieldAddr lm)
open SlotModel.SysTransition (IssuedCall Queued AnswerWords slotNum current_load)
open SlotModel.Schedule (Parked OutsideScan NextSelection current successor modeAddr
  scan_managed next_plan_driver held_answer)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j n : Nat} {up : Bool} {i : Fin 16} {ip r : Addr}

theorem scan (a : Dual up e sig b k x) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b k) (path : Span e sig (SlotModel.KernelChecked w e sig) k x j y)
    (fr : Frame OutsideScan x.cpu.external y.cpu.external) : Dual up e sig b j y := by
  cases up
  · exact RunService.Unused.through a hb path fun s => s.live.quiet.2.2
  · exact scan_managed a hb cov path fr

end Kernel.Proofs.Direct.DmaRun.Dual
