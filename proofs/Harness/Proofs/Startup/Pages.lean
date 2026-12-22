import Kernel.Spec.Machine.Virtual
import Harness.Proofs.Startup.RingThree

set_option autoImplicit false
set_option maxRecDepth 4096
namespace JobChannel.Startup.RingThree
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout Kernel.Spec.Elf

def path (a : Placement) (page : Nat) : Path :=
  ⟨word (a.root+1) 0x27, word (a.root+2) 0x27, word (a.root+3) 0x27,
   word (a.data+page) 0x67⟩

variable {a : Placement} {n : Nat} {ram : Ram}

theorem parent_bits (frame : Nat) (h : frame < 2^36) :
    let v := word frame 0x27
    v.extractLsb' 0 1 = 1 ∧ v.extractLsb' 2 1 = 1 ∧ v.extractLsb' 5 1 = 1 ∧
    v.extractLsb' 7 1 = 0 ∧ v.extractLsb' 63 1 = 0 := by
  dsimp only
  repeat' first | constructor | apply BitVec.eq_of_toNat_eq
  all_goals
    simp [word, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    omega

theorem leaf_bits (frame : Nat) (h : frame < 2^36) :
    let v := word frame 0x67
    v.extractLsb' 0 1 = 1 ∧ v.extractLsb' 2 1 = 1 ∧ v.extractLsb' 5 1 = 1 ∧
    v.extractLsb' 6 1 = 1 ∧ v.extractLsb' 63 1 = 0 := by
  dsimp only
  repeat' first | constructor | apply BitVec.eq_of_toNat_eq
  all_goals
    simp [word, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    omega

theorem permission (a : Placement) (page : Nat) (lt : page < 512) :
    (path a page).Ready ∧ UserPath (path a page) := by
  have := a.small
  have := a.before
  obtain ⟨p4,u4,a4,s4,x4⟩ := parent_bits (a.root+1) (by omega)
  obtain ⟨p3,u3,a3,s3,x3⟩ := parent_bits (a.root+2) (by omega)
  obtain ⟨p2,u2,a2,s2,x2⟩ := parent_bits (a.root+3) (by omega)
  obtain ⟨p1,u1,a1,d1,x1⟩ := leaf_bits (a.data+page) (by omega)
  exact ⟨⟨p4,p3,p2,p1,s4,s3,s2,a4,a3,a2,a1,d1,x4,x3,x2,x1⟩,u4,u3,u2,u1⟩

theorem slot_at (frame flags : Nat) (bound : frame < 2^36) (low : flags < 4096)
    (v : BitVec 64) (shift : Nat) :
    slot (word frame flags) v shift =
      word frame (((v.toNat / 2^shift) % 512) * 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [Harness.Proofs.KernelSupport.KernelRamModel.slot_toNat]
  simp only [word, BitVec.toNat_ofNat, Nat.reducePow]
  have := Nat.mod_lt (v.toNat / 2^shift) (by decide : 0 < 512)
  omega

theorem resolves (a : Placement) {va : Address}
    (low : 2^32 ≤ va.toNat) (high : va.toNat < 2^32 + 2^21) :
    let n := va.toNat - 2^32
    physical (path a (n/4096)).pte va = word a.data n := by
  have := a.small
  dsimp only
  apply BitVec.eq_of_toNat_eq
  rw [Harness.Proofs.KernelSupport.KernelRamModel.physical_toNat]
  simp only [path,word,BitVec.toNat_ofNat,Nat.reducePow]
  omega

end JobChannel.Startup.RingThree
