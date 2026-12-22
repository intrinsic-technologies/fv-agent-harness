import Kernel.Proofs.MemoryInputs

namespace Kernel.Proofs.Direct.Cache
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def addressMask (w : Int) : Addr := Runtime.BitSlice.get (Int.ofNat (2^w.toNat)-1) 0 64

def device (p : Addr) : Prop := 2^31 ≤ p.toNat ∧ p.toNat < 2^32

def RamAddress (p : Addr) : Prop :=
  0x100000 ≤ p.toNat ∧ p.toNat < 2^38 ∧ ¬ device p

inductive Range (p : Addr) : Memory_Type → Prop
  | ram (h : RamAddress p) : Range p .Memory_Type_Write_Back
  | io (h : device p) : Range p .Memory_Type_Strong_Uncacheable

variable {p : Addr} {w : Int} {t : Memory_Type}

theorem Range.size (h : Range p t) : 0x100000 ≤ p.toNat ∧ p.toNat < 2^38 := by
  cases h with
  | ram h => exact ⟨h.1,h.2.1⟩
  | io h => unfold device at h; omega

theorem mask_equal (hw : 46 ≤ w ∧ w ≤ 52) :
    ((0x00003f8000000800#64 &&& addressMask w) &&& 0xfffffffffffff000#64) = 0x00003f8000000000#64 ∧
    ((0x00003fff80000800#64 &&& addressMask w) &&& 0xfffffffffffff000#64) = 0x00003fff80000000#64 ∧
    0x0000003fffffffff#64 &&& ~~~addressMask w = 0#64 := by
  rcases Walk.width_cases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩

theorem upper_zero (h : p.toNat < 2^38) : p.extractLsb' 38 26 = 0#26 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb',Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt h]

theorem valid_address (h : p.toNat < 2^38) (hw : 46 ≤ w ∧ w ≤ 52) :
    p &&& ~~~addressMask w = 0#64 := by
  have hi := upper_zero h
  have cl : p &&& 0x0000003fffffffff#64 = p := by bv_kernel
  exact (congrArg (fun x => x &&& ~~~addressMask w) cl.symm).trans (by
    rw [BitVec.and_assoc,(mask_equal hw).2.2,BitVec.and_zero])

theorem low_mask (h : p.toNat < 2^38) : p &&& 0x00003f8000000000#64 = 0#64 := by
  have hi := upper_zero h
  bv_kernel

theorem io_mask (h : p.toNat < 2^38) :
    p &&& 0x00003fff80000000#64 = 0x80000000#64 ↔ device p := by
  have hi := upper_zero h
  have e : p &&& 0x00003fff80000000#64 = 0x80000000#64 ↔ p.extractLsb' 31 33 = 1#33 := by
    bv_kernel
  rw [e]
  have m : p.extractLsb' 31 33 = 1#33 ↔ device p := by
    have : (p.extractLsb' 31 33).toNat = p.toNat/2^31 := by
      rw [BitVec.extractLsb',BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (by omega)]
    unfold device
    rw [← BitVec.toNat_inj,this]
    simp only [BitVec.reduceToNat]
    omega
  exact m

end Kernel.Proofs.Direct.Cache
