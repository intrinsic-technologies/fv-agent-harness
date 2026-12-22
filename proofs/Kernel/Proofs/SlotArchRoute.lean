import Kernel.Proofs.ProcessRunKillFramed
import Kernel.Proofs.RoleLoaderSysArchCompose
import Kernel.Proofs.PrepCopyPipeFs

namespace Kernel.Proofs.Direct.SlotModel.SysArch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false

theorem Checked.protectedFs (i : Fin 16) (v : Addr) :
    Avoids Driver.Protected (Write.store (fieldAddr i 736) v).journal := by
  have pos := field_nat i (off := 736) (by decide)
  have := i.isLt
  exact Driver.protectedStore (Kernel.Proofs.Direct.SlotModel.SysArch.protectedFs i v) (by rw [pos]; omega) (.inl (by rw [pos]; omega))

theorem Framed.protectedFs (i : Fin 16) (v : Addr) :
    Avoids Driver.Framed.Protected (Write.store (fieldAddr i 736) v).journal := by
  have pos := field_nat i (off := 736) (by decide)
  have := i.isLt
  exact Driver.Framed.protect (Checked.protectedFs i v) (by rw [pos]; omega) (.inl ⟨by rw [pos]; omega,by rw [pos]; omega⟩)

end Kernel.Proofs.Direct.SlotModel.SysArch

set_option maxRecDepth 40000

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.SysArch.Checked Safe.check_runnable
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.SysArch.Checked Safe.check_block
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.SysArch.Checked Safe.unwind
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.SysArch.Checked Safe.result_store
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.SysArch.Checked Safe.Reply.nonblocking
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.SysArch.Checked Safe.routeArchPrctl
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.SysArch.Checked Safe.tail20847c
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.SysArch.Checked Safe.Rejected.answer
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysArch Kernel.Proofs.Direct.SlotModel.SysArch.Checked archRoute
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysArch Kernel.Proofs.Direct.SlotModel.SysArch.Checked archBad
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysArch Kernel.Proofs.Direct.SlotModel.SysArch.Checked ArchRoute.rejected
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysArch Kernel.Proofs.Direct.SlotModel.SysArch.Checked rejectedAnswer
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysArch Kernel.Proofs.Direct.SlotModel.SysArch.Checked storeEntry
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysArch Kernel.Proofs.Direct.SlotModel.SysArch.Checked choiceEntry
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysArch Kernel.Proofs.Direct.SlotModel.SysArch.Checked activeEntry
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysArch Kernel.Proofs.Direct.SlotModel.SysArch.Checked fsArgs
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysArch Kernel.Proofs.Direct.SlotModel.SysArch.Checked afterWrite
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysArch Kernel.Proofs.Direct.SlotModel.SysArch.Checked afterReply
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysArch Kernel.Proofs.Direct.SlotModel.SysArch.Checked acceptedToBase
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysArch Kernel.Proofs.Direct.SlotModel.SysArch.Checked replyAt
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysArch.Checked Kernel.Proofs.Direct.SlotModel.SysArch.Framed Safe.check_runnable
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysArch.Checked Kernel.Proofs.Direct.SlotModel.SysArch.Framed Safe.check_block
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysArch.Checked Kernel.Proofs.Direct.SlotModel.SysArch.Framed Safe.unwind
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysArch.Checked Kernel.Proofs.Direct.SlotModel.SysArch.Framed Safe.result_store
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysArch.Checked Kernel.Proofs.Direct.SlotModel.SysArch.Framed Safe.Reply.nonblocking
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysArch.Checked Kernel.Proofs.Direct.SlotModel.SysArch.Framed Safe.routeArchPrctl
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysArch.Checked Kernel.Proofs.Direct.SlotModel.SysArch.Framed Safe.tail20847c
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysArch.Checked Kernel.Proofs.Direct.SlotModel.SysArch.Framed Safe.Rejected.answer
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysArch.Checked Kernel.Proofs.Direct.SlotModel.SysArch.Framed archRoute
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysArch.Checked Kernel.Proofs.Direct.SlotModel.SysArch.Framed archBad
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysArch.Checked Kernel.Proofs.Direct.SlotModel.SysArch.Framed ArchRoute.rejected
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysArch.Checked Kernel.Proofs.Direct.SlotModel.SysArch.Framed rejectedAnswer
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysArch.Checked Kernel.Proofs.Direct.SlotModel.SysArch.Framed storeEntry
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysArch.Checked Kernel.Proofs.Direct.SlotModel.SysArch.Framed choiceEntry
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysArch.Checked Kernel.Proofs.Direct.SlotModel.SysArch.Framed activeEntry
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysArch.Checked Kernel.Proofs.Direct.SlotModel.SysArch.Framed fsArgs
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysArch.Checked Kernel.Proofs.Direct.SlotModel.SysArch.Framed afterWrite
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysArch.Checked Kernel.Proofs.Direct.SlotModel.SysArch.Framed afterReply
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysArch.Checked Kernel.Proofs.Direct.SlotModel.SysArch.Framed acceptedToBase
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysArch.Checked Kernel.Proofs.Direct.SlotModel.SysArch.Framed replyAt
