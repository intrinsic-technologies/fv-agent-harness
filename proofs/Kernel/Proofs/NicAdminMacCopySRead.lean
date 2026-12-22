import Kernel.Proofs.NicAdminMacTrackSRead
import Kernel.Proofs.SlotCopyRxCheck
import Kernel.Proofs.NicAdminMacWriteRxCheck

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open Kernel.Spec Kernel.Spec.Layout

theorem _root_.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.UserRun.private_slot
    {p : Addr} (hit : ServicePage.contains p) : (c6iMetalLayout.slotRange 0).contains p := hit

theorem _root_.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.UserCopy.Bulk.slot_private
    {i : Fin 16} {p : Addr} (ne : i ≠ 0) (h : (c6iMetalLayout.slotRange i).contains p) :
    ¬ ServicePage.contains p :=
  ForkTame.offService ne h

tames_read SlotModel.StackCopy.UserCopy.Bulk.copyInX
tames_read SlotModel.StackCopy.UserCopy.Bulk.copyOutX
tames_read SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.sys_writeSplitP
end Kernel.Proofs.Direct.SlotModel.HighCert
