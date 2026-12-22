import Kernel.Proofs.NicAdminMacTrackRxReplay
import Kernel.Proofs.SlotCopyRxCheck
import Kernel.Proofs.NicAdminMacPhysRead
import Kernel.Proofs.RunServiceRamfsWriteRxCheck
import Kernel.Proofs.NicAdminMacWriteTrap

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
tamexd_read SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.sys_writeSplitP
end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {i : Fin 16} {s ret : Addr} {k : Nat} {x : View} {p : Addr}

keep_read SlotModel.SysTransition.writeTrapPlanK
keep_read SlotModel.SysTransition.writeTrapPlanRaw

theorem sys_writeX {C : Prop} (hw : valid w) (Ci : C → i ≠ 0)
    (src : DwordCompare.Write.Source w i s ret x) :
    DwordCompare.Write.SplitWrite (HighCert.ATrackX w C PhysKeep (fun _ => False) (HighCopy.PoolLog w))
      w x i s ret :=
    StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.sys_writeSplitP
      hw Ci src (RamfsWrite.fileCallsTameX hw C src)

end Kernel.Proofs.Direct.SlotModel.SysTransition
