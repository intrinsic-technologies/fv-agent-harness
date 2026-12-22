import Kernel.Proofs.ProcessOutsideGetpid
import Kernel.Proofs.SlotArchRoute

namespace Kernel.Proofs.Direct.ProcessOutside.Arch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.ProcessRun (fieldAddr field_nat)
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

theorem protectedFs (i : Fin 16) (v : Addr) :
    Avoids Save.Protected (Write.store (fieldAddr i 736) v).journal := by
  have pos := field_nat i (off := 736) (by decide)
  have := i.isLt
  exact Save.protect (SlotModel.SysArch.Framed.protectedFs i v)
    (by rw [pos]; omega) (.inl ⟨by rw [pos]; omega,by rw [pos]; omega⟩)

outside_driver_in Kernel.Proofs.Direct.SlotModel.SysArch.Framed
  Kernel.Proofs.Direct.ProcessOutside.Arch Safe.check_runnable
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysArch.Framed
  Kernel.Proofs.Direct.ProcessOutside.Arch Safe.check_block
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysArch.Framed
  Kernel.Proofs.Direct.ProcessOutside.Arch Safe.unwind
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysArch.Framed
  Kernel.Proofs.Direct.ProcessOutside.Arch Safe.result_store
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysArch.Framed
  Kernel.Proofs.Direct.ProcessOutside.Arch Safe.Reply.nonblocking
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysArch.Framed
  Kernel.Proofs.Direct.ProcessOutside.Arch Safe.routeArchPrctl
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysArch.Framed
  Kernel.Proofs.Direct.ProcessOutside.Arch Safe.tail20847c
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysArch.Framed
  Kernel.Proofs.Direct.ProcessOutside.Arch Safe.Rejected.answer
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysArch.Framed
  Kernel.Proofs.Direct.ProcessOutside.Arch archRoute
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysArch.Framed
  Kernel.Proofs.Direct.ProcessOutside.Arch archBad
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysArch.Framed
  Kernel.Proofs.Direct.ProcessOutside.Arch ArchRoute.rejected
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysArch.Framed
  Kernel.Proofs.Direct.ProcessOutside.Arch rejectedAnswer
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysArch.Framed
  Kernel.Proofs.Direct.ProcessOutside.Arch storeEntry
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysArch.Framed
  Kernel.Proofs.Direct.ProcessOutside.Arch choiceEntry
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysArch.Framed
  Kernel.Proofs.Direct.ProcessOutside.Arch activeEntry
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysArch.Framed
  Kernel.Proofs.Direct.ProcessOutside.Arch fsArgs
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysArch.Framed
  Kernel.Proofs.Direct.ProcessOutside.Arch afterWrite
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysArch.Framed
  Kernel.Proofs.Direct.ProcessOutside.Arch afterReply
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysArch.Framed
  Kernel.Proofs.Direct.ProcessOutside.Arch acceptedToBase
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysArch.Framed
  Kernel.Proofs.Direct.ProcessOutside.Arch replyAt

end Kernel.Proofs.Direct.ProcessOutside.Arch
