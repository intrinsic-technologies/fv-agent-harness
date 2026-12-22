import Kernel.Proofs.UserCopyBoundary

namespace Kernel.Proofs.Direct.CopyGuard
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 4096

namespace Target
variable {sp q len t : Addr}

theorem stack (low : 0x1220000 ≤ q.toNat) (high : q.toNat + len.toNat ≤ 0x1240000)
    (after : sp.toNat + 8 ≤ q.toNat) (bound : q.toNat + len.toNat ≤ sp.toNat + 8 + 256) :
    Target sp q len := by
  intro p lo hi
  right
  change (0x1220000 ≤ p.toNat ∧ p.toNat < 0x1240000) ∧
    sp.toNat + 8 ≤ p.toNat ∧ p.toNat < sp.toNat + 8 + 256
  omega

theorem execPointer : Target 0x123fe98 0x123fec0 8 :=
  stack (by decide) (by decide) (by decide) (by decide)

theorem vectors (low : 0x1220060 ≤ t.toNat) (high : t.toNat + 384 ≤ 0x123fff8)
    (size : len.toNat ≤ 256) : Target (t+56) (t+64) len := by
  have a : (t+56).toNat = t.toNat+56 := by rw [BitVec.toNat_add]; simp; omega
  have b : (t+64).toNat = t.toNat+64 := by rw [BitVec.toNat_add]; simp; omega
  apply stack <;> omega

theorem poll (low : 0x12201b8 ≤ t.toNat) (high : t.toNat ≤ 0x123fff0)
    (size : len.toNat ≤ 256) : Target (t-424+72) (t-344) len := by
  have a : (t-424+72).toNat = t.toNat-352 := by
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.reduceToNat]
    omega
  have b : (t-344).toNat = t.toNat-344 := by
    simp only [BitVec.toNat_sub,BitVec.reduceToNat]
    omega
  apply stack <;> omega

theorem write (size : len.toNat ≤ 4096) : Target sp 0x629980 len := by
  intro p lo hi
  left
  refine ⟨⟨0x629980,4096⟩,List.Mem.head _,?_⟩
  change 0x629980 ≤ p.toNat ∧ p.toNat < 0x629980 + 4096
  change 0x629980 ≤ p.toNat at lo
  change p.toNat < 0x629980 + len.toNat at hi
  omega

theorem execString (used : t.toNat ≤ 0x1000) :
    Target sp (t+0x210b20) (0x1000-t) := by
  rw [BitVec.add_comm]
  intro p lo hi
  left
  refine ⟨⟨0x210b20,4096⟩,List.Mem.tail _ (List.Mem.head _),?_⟩
  change 0x210b20 ≤ p.toNat ∧ p.toNat < 0x210b20 + 4096
  simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.reduceToNat] at lo hi
  omega

theorem path (exactBuf : q = 0x629300 ∨ q = 0x629440) : Target sp q 256 := by
  intro p lo hi
  left
  refine ⟨⟨q,256⟩,?_,lo,hi⟩
  rcases exactBuf with rfl | rfl
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

end Target
end Kernel.Proofs.Direct.CopyGuard
