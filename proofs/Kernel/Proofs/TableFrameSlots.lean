import Kernel.Proofs.TableFrameStore
import Kernel.Proofs.UcWalkSlots
import Kernel.Proofs.BusMemory

namespace Kernel.Proofs.Direct.BootPT
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform UcWalk
set_option autoImplicit false

variable {m n : Ram} {u : Uart.Bus} {bits : Nat}

theorem slots_keep (h : Slots m) (hf : Frame ucUsed m n) : Slots n :=
  ⟨h.nic0.frame hf UcWord.nic0.byte,
   h.nic1.frame hf UcWord.nic1.byte,
   h.uart0.frame hf UcWord.uart0.byte,
   h.nicDir.frame hf UcWord.nicDir.byte,
   h.uartDir.frame hf UcWord.uartDir.byte,
   h.nicPtr.frame hf UcWord.nicPtr.byte,
   h.uartPtr.frame hf UcWord.uartPtr.byte⟩

end Kernel.Proofs.Direct.BootPT
