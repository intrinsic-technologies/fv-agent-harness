import Kernel.Proofs.HighCert
import Kernel.Proofs.NanoTimeSysEntry

namespace Kernel.Proofs.Direct.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {s ret tick : Addr} {x y z : View} {i : Fin 16}

theorem Stack.bulk (h : Stack s) : Inside Workspace (s-72) 80 := by
  have lo := h.lo
  have hi := h.hi
  have minus : (s-72).toNat = s.toNat - 72 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 72 ≤ _; omega))
  exact ⟨by omega,by omega,fun p a b => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem Stack.noDma (stack : Stack s) (k : Nat) (hk : k < 16) :
    ¬ HighCert.Dma (s+16+bump k) := by
  have hi := stack.hi
  have off : (s+16).toNat = s.toNat + 16 := addr_sum s 16 (by omega)
  unfold HighCert.Dma bump
  rw [addr_sum _ _ (by omega)]
  omega

theorem Stack.userBuffer (stack : Stack s) (i : Fin 16) :
    Separate (s+16) 16 (c6iMetalLayout.slotRange i).base (c6iMetalLayout.slotRange i).size := by
  have hi := stack.hi
  have off : (s+16).toNat = s.toNat + 16 := addr_sum s 16 (by omega)
  obtain ⟨lo,up,_⟩ := c6iMetalLayout_slotBounds i
  unfold Separate
  omega

theorem Stack.afterCopy (stack : Stack s) {m n : Ram}
    (frame : Frame (fun p => ¬ Window (s-88).toNat 88 p ∧
        ¬ (c6iMetalLayout.slotRange i).contains p) m n) :
    Frame (Window (s.toNat+32) 40) m n := by
  have lo := stack.lo
  have hi := stack.hi
  have minus : (s-88).toNat = s.toNat - 88 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 88 ≤ _; omega))
  apply frame.mono
  intro p hp
  unfold Window at hp
  refine ⟨by unfold Window; omega,?_⟩
  intro user
  have low := Nat.le_trans (c6iMetalLayout_slotBounds i).1 user.1
  omega

end Kernel.Proofs.Direct.NanoTime.Sys
