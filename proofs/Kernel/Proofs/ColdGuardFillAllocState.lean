import Kernel.Proofs.UserAllocRunBounds
import Kernel.Proofs.UserAllocRunCursor
import Kernel.Proofs.UserMapRunPage
import Kernel.Proofs.HighCertSlot

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.UserAlloc (kept cursor4K cursor4K_nat)
open Kernel.Proofs.Direct.UserMap (LayoutWords Small Mapped pte frameBase countAddr count_nat mapCost)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

def offIteration (s : Fin 16) (i : Nat) (p : Addr) :=
  ¬ Window 0x123fe80 64 p ∧ ¬ Window (frameBase s (cursor4K i)).toNat 4096 p ∧
  ¬ Window (pte s (cursor4K i)).toNat 8 p ∧ ¬ Window (countAddr s).toNat 8 p

variable {s : Fin 16} {i j stop c : Nat} {x y z : View} {m n : Ram} {pc dest p : Addr}

theorem smallCursor (hi : i < 16384) : Small (cursor4K i) := by
  unfold Small
  rw [cursor4K_nat (by omega)]
  omega

theorem pteCursor (s : Fin 16) (hi : i < 16384) :
    (pte s (cursor4K i)).toNat = (c6iMetalLayout.slotPml4 s).toNat + 0x3000 + 8*i := by
  rw [(smallCursor hi).pte_nat s,cursor4K_nat (by omega)]
  omega

theorem offIteration.kept (hi : i < 16384) (h : kept s p) : offIteration s i p := by
  obtain ⟨stack,count,leaf,page⟩ := h
  obtain ⟨_,lo,up⟩ := (smallCursor hi).frame_inside s
  unfold offIteration
  rw [count_nat,pteCursor s hi]
  unfold Window at *
  unfold PhysRange.contains at page
  omega

end Kernel.Proofs.Direct.SlotModel.UserAlloc
