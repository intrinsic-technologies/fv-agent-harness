import Kernel.Proofs.PrepParamsBranches

namespace Kernel.Proofs.Direct.UserAlloc.Unmap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {x y : View} {i : Fin 16} {a n : Addr}

def edge (i : Fin 16) : Addr := bump (hugeBytes i) + 0x200000000

theorem edge_nat : ∀ i : Fin 16, (edge i).toNat = 0x200000000 + hugeBytes i :=
  by decide +kernel

theorem base_branch (a : Addr) (f : StatusFlags) (of af : Bool) :
    (if condHolds 4#4 (shrSpec f of af 33 a).2 then 0x20bb31#64 else 0x20baef#64) =
      if 0x200000000 ≤ a.toNat then 0x20baef else 0x20bb31 := by
  change (if a >>> 33 == 0 then 0x20bb31#64 else 0x20baef#64) = _
  have eq : a >>> 33 = 0 ↔ a.toNat < 0x200000000 := by
    rw [addr_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    change a.toNat / 2^33 = 0 ↔ _
    omega
  simp only [beq_iff_eq,eq]
  split <;> split <;> first | rfl | omega

theorem huge_mask (a : Addr) :
    (a.setWidth 32 &&& 0x1fffff#32) = 0 ↔ a.toNat % 0x200000 = 0 := by
  have eq (x : BitVec 32) : x = 0 ↔ x.toNat = 0 :=
    ⟨fun h => congrArg BitVec.toNat h, fun h => BitVec.eq_of_toNat_eq h⟩
  rw [eq,BitVec.toNat_and,BitVec.toNat_setWidth]
  change (a.toNat % 2^32 &&& (2^21 - 1)) = 0 ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (show 2^21 ∣ 2^32 from ⟨2^11,by decide⟩)] <;> rfl

theorem align_branch (a : Addr) (af : Bool) :
    (if condHolds 5#4 (andSpec af (a.setWidth 32) 0x1fffff#32).2 then
      0x20bb31#64 else 0x20bafc#64) =
      if a.toNat % 0x200000 = 0 then 0x20bafc else 0x20bb31 := by
  change (if (!(a.setWidth 32 &&& 0x1fffff#32 == 0)) then 0x20bb31#64 else 0x20bafc#64) = _
  by_cases ok : a.toNat % 0x200000 = 0
  · simp [ok,(huge_mask a).mpr ok]
  · simp [ok]
    exact mt (huge_mask a).mp ok

theorem upper_branch (i : Fin 16) (a : Addr) :
    (if condHolds 6#4 (cmpSpec (edge i) a) then 0x20bb31#64 else 0x20bb0e#64) =
      if a.toNat < 0x200000000 + hugeBytes i then 0x20bb0e else 0x20bb31 := by
  have cmp : condHolds 6#4 (cmpSpec (edge i) a) = decide ((edge i).toNat ≤ a.toNat) :=
    PrepParams.cmp_jbe _ _
  simp only [cmp,edge_nat,decide_eq_true_eq]
  split <;> split <;> first | rfl | omega

theorem extent_branch (ok : a.toNat < 0x200000000 + hugeBytes i) (n : Addr) :
    (if condHolds 2#4 (cmpSpec (edge i - a) n) then 0x20bb31#64 else 0x20bb16#64) =
      if a.toNat + n.toNat ≤ 0x200000000 + hugeBytes i then 0x20bb16 else 0x20bb31 := by
  have hi : a ≤ edge i := BitVec.le_def.mpr (by rw [edge_nat]; omega)
  change (if decide ((edge i - a).toNat < n.toNat) then _ else _) = _
  simp only [BitVec.toNat_sub_of_le hi,edge_nat,decide_eq_true_eq]
  split <;> split <;> first | rfl | omega

end Kernel.Proofs.Direct.UserAlloc.Unmap
