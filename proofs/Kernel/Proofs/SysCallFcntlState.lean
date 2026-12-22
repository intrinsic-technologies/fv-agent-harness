import Kernel.Proofs.ColdGuardSlotFcntlSearch
import Kernel.Proofs.SysTransitionDelivery

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Sys
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (Fresh Origin AtDispatchEntry)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {t : TraceStates} {k : Nat} {i p : Fin 16} {ip ret : Addr} {c : PlatformState}
  {u x y z : View} {r : Ram} {act : Action}

theorem area_low {q : Addr} (hq : BootPT.area q) : 0x1a00000 ≤ q.toNat := hq.1

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Sys
