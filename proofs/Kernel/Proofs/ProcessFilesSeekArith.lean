import Kernel.Proofs.PrepMapSeekChoice

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open SlotModel.SysSeek (Decision arithmetic regular invalid)
open SlotModel.DwordCompare.Write (position sizeNow)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {m : Ram} {o : Fin 128} {base delta whence : Addr} {n : Nat}

theorem seekSum (low : base.toNat < 2^63) (ok : (base + delta).toInt ≥ 0) :
    ((base + delta).toNat : Int) = (base.toNat : Int) + delta.toInt := by
  have hn := BitVec.toNat_add base delta
  have high : (base + delta).toNat < 2^63 := by
    rw [BitVec.toInt_eq_toNat_cond] at ok
    split at ok <;> omega
  rw [BitVec.toInt_eq_toNat_cond]
  have ht := delta.isLt
  change delta.toNat < 2^64 at ht
  by_cases fit : base.toNat + delta.toNat < 2^64
  · rw [Nat.mod_eq_of_lt fit] at hn
    split <;> omega
  have wrapped : (base.toNat + delta.toNat) % 2^64 = base.toNat + delta.toNat - 2^64 := by
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [wrapped] at hn
  split <;> omega

theorem seekArithmetic (low : base.toNat < 2^63)
    (ok : (arithmetic o n base delta).result.toInt ≥ 0) :
    (arithmetic o n base delta).write = some o ∧
    ((arithmetic o n base delta).result.toNat : Int) = (base.toNat : Int) + delta.toInt := by
  unfold arithmetic at ok ⊢
  split
  · rename_i h
    rw [ite_eq_left h] at ok
    exact absurd ok (by decide : ¬ invalid.toInt ≥ 0)
  rename_i h
  rw [ite_eq_right h] at ok
  split
  · rename_i g
    rw [ite_eq_left g] at ok
    exact absurd ok (by decide : ¬ invalid.toInt ≥ 0)
  rename_i g
  exact ⟨rfl,seekSum low (by omega)⟩

theorem seekRegular (pos : (position m o).toNat < 2^63) (size : (sizeNow m o).toNat < 2^63)
    (ok : (regular m o delta whence).result.toInt ≥ 0) :
    (regular m o delta whence).write = some o ∧ whence.toNat ≤ 2 ∧
    ((regular m o delta whence).result.toNat : Int) =
      ((if whence.toNat = 0 then 0 else if whence.toNat = 1 then
        (position m o).toNat else (sizeNow m o).toNat : Nat) : Int) + delta.toInt := by
  unfold regular at ok ⊢
  by_cases zero : whence = 0
  · rw [ite_eq_left zero] at ok ⊢
    obtain ⟨row,sum⟩ := seekArithmetic (by decide) ok
    subst whence
    exact ⟨row,by decide,sum⟩
  rw [ite_eq_right zero] at ok ⊢
  by_cases last : whence = 2
  · rw [ite_eq_left last] at ok ⊢
    obtain ⟨row,sum⟩ := seekArithmetic size ok
    subst whence
    exact ⟨row,by decide,sum⟩
  rw [ite_eq_right last] at ok ⊢
  by_cases cur : whence = 1
  · rw [ite_eq_left cur] at ok ⊢
    obtain ⟨row,sum⟩ := seekArithmetic pos ok
    subst whence
    exact ⟨row,by decide,sum⟩
  rw [ite_eq_right cur] at ok
  exact absurd ok (by decide : ¬ invalid.toInt ≥ 0)

end Kernel.Proofs.Direct.ProcessFiles
