import Kernel.Proofs.RandomRunSlotReply
import Kernel.Proofs.HighCopyRanges
import Kernel.Proofs.HighCertSlot

namespace Kernel.Proofs.Direct.SlotModel.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.RandomRun (AtCopy capped capped_bound)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 300000

variable {x y : View} {n : Nat}

structure Source (i : Fin 16) (x y : View) : Prop extends AtCopy x y where
  read : HighCert.Read y.ram y.regs[2] 0x629980 (capped x.regs[2])
  stack : Separate 0x123fe40 96 0x629980 (capped x.regs[2])
  slot : Separate (c6iMetalLayout.slotRange i).base (c6iMetalLayout.slotRange i).size
    0x629980 (capped x.regs[2])

theorem source (i : Fin 16) (a : AtCopy x y) (p : Present y.ram) : Source i x y := by
  obtain ⟨inp,stack⟩ := a.buffer
  rw [a.src] at inp stack
  refine ⟨a,?_,stack,?_⟩
  · rw [a.src]
    exact Direct.HighCopy.low_read inp p
  · have lo := (c6iMetalLayout_slotBounds i).1
    have hi := (c6iMetalLayout_slotBounds i).2.1
    have bound := capped_bound x.regs[2]
    unfold Separate
    change _ ∧ 0x629980 + capped x.regs[2] ≤ 2^64 ∧ (_ ∨ 0x629980 + capped x.regs[2] ≤ _)
    omega

end Kernel.Proofs.Direct.SlotModel.RandomRun
