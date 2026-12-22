import Kernel.Proofs.ScheduleRunBases
import Kernel.Proofs.UserInstrFull
import X86Proofs.Core.BvKernel.Tactic

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

private theorem slice_self (x : Addr) (lo n : Nat) (v : BitVec n) (h : lo + n ≤ 64) :
    (Runtime.setSlice x lo n v).extractLsb' lo n = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb',decide_eq_true hi,Bool.true_and,
    getLsbD_setSlice _ _ _ _ _ (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

private theorem slice_other (x : Addr) (lo n : Nat) (v : BitVec n) (k w : Nat)
    (inBounds : k + w ≤ 64) (disjoint : k + w ≤ lo ∨ lo + n ≤ k) :
    (Runtime.setSlice x lo n v).extractLsb' k w = x.extractLsb' k w := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',
    getLsbD_setSlice _ _ _ _ _ (by omega),ite_eq_right (by omega)]

private theorem slice_zero (lo n : Nat) :
    Runtime.setSlice (0 : Addr) lo n (0 : BitVec n) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_setSlice _ _ _ _ _ hj]
  split <;> simp

private theorem read_own (d : Runtime.InitializedBits 64) (lo n : Int) (v : Runtime.Bits n)
    (h : lo.toNat + n.toNat ≤ 64) :
    ((d.writeSlice lo n v).readSlice lo n : Except (Runtime.Error Empty) _) = .ok v := by
  cases d with
  | mk p u =>
    simp only [writeSlice_mk,Runtime.InitializedBits.readSlice,bitSlice_get_bitVec,
      slice_self p _ _ v h,slice_self u _ _ 0 h,beq_self_eq_true,↓reduceIte]
    rfl

private theorem read_other (d : Runtime.InitializedBits 64) (lo n : Int)
    (v : Runtime.Bits n) (k w : Int) (inBounds : k.toNat + w.toNat ≤ 64)
    (disjoint : k.toNat + w.toNat ≤ lo.toNat ∨ lo.toNat + n.toNat ≤ k.toNat) :
    ((d.writeSlice lo n v).readSlice k w : Except (Runtime.Error Empty) _) = d.readSlice k w := by
  cases d with
  | mk p u =>
    simp only [writeSlice_mk,Runtime.InitializedBits.readSlice,bitSlice_get_bitVec,
      slice_other p _ _ v _ _ inBounds disjoint,slice_other u _ _ 0 _ _ inBounds disjoint]

private theorem low_join (a : BitVec 32) :
    BitVec.append (BitVec.append (a.extractLsb' 24 8) (a.extractLsb' 16 8))
      (a.extractLsb' 0 16) = a := by
  bv_kernel

private theorem high_join (a : Addr) :
    Runtime.concatBits (leftSize := 32) (rightSize := 32)
      (a.extractLsb' 32 32) (a.extractLsb' 0 32) = a := by
  change BitVec.ofNat 64 (((a.extractLsb' 32 32).toNat <<< 32) +
    (a.extractLsb' 0 32).toNat) = a
  apply BitVec.eq_of_toNat_eq
  have lt := a.isLt
  simp only [BitVec.toNat_ofNat,BitVec.extractLsb',Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq,Nat.reducePow] at lt ⊢
  omega

variable {seg : Segment} {v : Addr}

theorem withBase_eq (seg : Segment) (v : Addr) :
    withBase seg v = {seg with
      descriptor := ((seg.descriptor.writeSlice 16 16 ((v.extractLsb' 0 32).extractLsb' 0 16)).writeSlice
        32 8 ((v.extractLsb' 0 32).extractLsb' 16 8)).writeSlice 56 8
        ((v.extractLsb' 0 32).extractLsb' 24 8)
      descriptor_high := seg.descriptor_high.writeSlice 0 32
        ((v.extractLsb' 32 32).extractLsb' 0 32)} := rfl

theorem withBase_base (seg : Segment) (v : Addr) :
    Get_Segment_Base (withBase seg v) = .ok v := by
  rw [withBase_eq]
  unfold Get_Segment_Base Descriptor_High.Base_High.partial Segment_Descriptor.Base.partial
  rw [read_own _ 0 32 _ (by decide),read_own _ 56 8 _ (by decide),
    read_other _ 56 8 _ 32 8 (by decide) (.inl (by decide)),read_own _ 32 8 _ (by decide),
    read_other _ 56 8 _ 16 16 (by decide) (.inl (by decide)),
    read_other _ 32 8 _ 16 16 (by decide) (.inl (by decide)),read_own _ 16 16 _ (by decide)]
  change Except.ok (ε := Runtime.Error Empty)
    (Runtime.concatBits (leftSize := 32) (rightSize := 32)
      ((v.extractLsb' 32 32).extractLsb' 0 32)
      (BitVec.append (BitVec.append ((v.extractLsb' 0 32).extractLsb' 24 8)
        ((v.extractLsb' 0 32).extractLsb' 16 8)) ((v.extractLsb' 0 32).extractLsb' 0 16))) = _
  rw [low_join,BitVec.extractLsb'_eq_self,high_join]

theorem withBase_role {is64 : Bool} (h : UserInstr.Role seg is64) :
    UserInstr.Role (withBase seg v) is64 := by
  rw [withBase_eq]
  exact ⟨h.code,h.stack,h.data⟩

theorem withBase_valid (h : UserInstr.ValidData seg) : UserInstr.ValidData (withBase seg v) := by
  rw [withBase_eq]
  refine ⟨h.1,fun valid => ?_⟩
  obtain ⟨d,hd⟩ := h.2 valid
  refine ⟨Runtime.setSlice (Runtime.setSlice (Runtime.setSlice d 16 16
      ((v.extractLsb' 0 32).extractLsb' 0 16)) 32 8 ((v.extractLsb' 0 32).extractLsb' 16 8))
      56 8 ((v.extractLsb' 0 32).extractLsb' 24 8),?_⟩
  change ((seg.descriptor.writeSlice 16 16 _).writeSlice 32 8 _).writeSlice 56 8 _ = _
  rw [hd,ofValue_eq_mk,writeSlice_mk,writeSlice_mk,writeSlice_mk]
  simp only [Int.reduceToNat,slice_zero]
  rfl

end Kernel.Proofs.Direct.Schedule
