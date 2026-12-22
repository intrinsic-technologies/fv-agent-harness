import Kernel.Proofs.Effects

namespace Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

variable {x : View} {p : Fin 16} {i : Nat}

theorem small32 {v : Addr} (hi : v.toNat ≤ 32) :
    (v.setWidth 32).setWidth 64 = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

end Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline
