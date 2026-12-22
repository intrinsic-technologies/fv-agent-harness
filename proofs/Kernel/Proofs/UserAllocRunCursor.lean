import Kernel.Proofs.UserImageRunLeaves
import Kernel.Proofs.UserAllocRunMunmapBody

namespace Kernel.Proofs.Direct.UserAlloc
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open SlotMap UserImage
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def cursor4K (i : Nat) := bump (0x100000000 + i * 4096)
def cursor2M (i : Nat) := bump (0x200000000 + i * 0x200000)

variable {i : Nat}

theorem cursor4K_nat (hi : i ≤ 16384) :
    (cursor4K i).toNat = 0x100000000 + i * 4096 := by
  rw [cursor4K,bump,addr_nat (by omega)]

theorem cursor2M_nat (hi : i ≤ 16384) :
    (cursor2M i).toNat = 0x200000000 + i * 0x200000 := by
  rw [cursor2M,bump,addr_nat (by omega)]

theorem cursor_small (hi : i < 16384) : cursor4K i >>> 26 = 0x40#64 := by
  apply (Unmap.window_test _).mpr
  unfold UserMap.Small
  rw [cursor4K_nat (by omega)]
  omega

theorem inc4K (i : Nat) : cursor4K i + 0x1000#64 = cursor4K (i+1) := by
  change bump (0x100000000 + i * 4096) + bump 4096 = bump (0x100000000 + (i+1) * 4096)
  rw [bump_add]
  congr 1
  omega

theorem inc2M (i : Nat) : cursor2M i + 0x200000#64 = cursor2M (i+1) := by
  change bump (0x200000000 + i * 0x200000) + bump 0x200000 = bump (0x200000000 + (i+1) * 0x200000)
  rw [bump_add]
  congr 1
  omega

theorem off4K (i : Nat) :
    cursor4K i + 0xffffffff00000000#64 = bump (i * 4096) := by
  rw [cursor4K,← bump_add,BitVec.add_comm (bump 0x100000000),BitVec.add_assoc]
  exact BitVec.add_zero _

theorem off2M (i : Nat) :
    cursor2M i + 0xfffffffe00000000#64 = bump (i * 0x200000) := by
  rw [cursor2M,← bump_add,BitVec.add_comm (bump 0x200000000),BitVec.add_assoc]
  exact BitVec.add_zero _

theorem index4K (hi : i < 16384) : bump (i*4096) >>> 12 = bump i := by
  rw [addr_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,bump,bump,
    addr_nat (by omega),addr_nat (by omega)]
  omega

theorem index2M (hi : i < 16384) : bump (i*0x200000) >>> 21 = bump i := by
  rw [addr_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,bump,bump,
    addr_nat (by omega),addr_nat (by omega)]
  omega

theorem byte4K (hi : i < 16384) : bump (i*4096) >>> 9 = BitVec.ofNat 64 (8*i) := by
  rw [addr_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,bump,
    addr_nat (by omega),addr_nat (by omega)]
  omega

theorem byte2M (hi : i < 16384) : bump (i*0x200000) >>> 18 = BitVec.ofNat 64 (8*i) := by
  rw [addr_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,bump,
    addr_nat (by omega),addr_nat (by omega)]
  omega

theorem store4K (s : Fin 16) (hi : i < 16384) :
    table s 3 + ((bump (i*4096) >>> 12) <<< 3) = cell s (3+i/512) (col i) := by
  rw [index4K hi,scaled]
  exact flat_cell _ _ _

theorem store2M (s : Fin 16) (hi : i < 16384) :
    table s 35 + ((bump (i*0x200000) >>> 21) <<< 3) = cell s (35+i/512) (col i) := by
  rw [index2M hi,scaled]
  exact flat_cell _ _ _

end Kernel.Proofs.Direct.UserAlloc
