import Kernel.Proofs.RunNmiIretLoad

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def ValidData (seg : Segment) : Prop :=
  seg.descriptor_valid.isSome ∧
  (seg.descriptor_valid = some true → ∃ d, seg.descriptor = Runtime.InitializedBits.ofValue d)

structure Segments {σ : Type} (s : X86.State σ) : Prop where
  ds : ValidData s.DS
  es : ValidData s.ES
  fs : ValidData s.FS
  gs : ValidData s.GS
  fsBase : ∃ a, Get_Segment_Base s.FS = .ok a
  gsBase : ∃ a, Get_Segment_Base s.GS = .ok a

def filtered (seg : Segment) : Segment :=
  (Invalidate_Inaccessible_Data_Segment 3 seg).toOption.getD seg

def oldBase (seg : Segment) : Addr := (Get_Segment_Base seg).toOption.getD 0

def restored (seg : Segment) (base : Addr) : Segment :=
  {nullStack seg with
    descriptor := Runtime.InitializedBits.ofValue
      (Segment_Descriptor.setBase 0 (base.extractLsb' 0 32))
    descriptor_high := Runtime.InitializedBits.ofValue
      (Descriptor_High.setBase_High 0 ((base.extractLsb' 32 32).extractLsb' 0 32))}

def based (seg : Segment) : Segment :=
  if (filtered seg).descriptor_valid = some false then restored seg (oldBase seg)
  else filtered seg

variable {seg : Segment}

theorem ValidData.result (h : ValidData seg) :
    Invalidate_Inaccessible_Data_Segment 3 seg = .ok (filtered seg) ∧
    ((filtered seg = seg ∧ seg.descriptor_valid = some true) ∨ filtered seg = nullStack seg) := by
  suffices ∃ t, Invalidate_Inaccessible_Data_Segment 3 seg = .ok t ∧
      ((t = seg ∧ seg.descriptor_valid = some true) ∨ t = nullStack seg) by
    obtain ⟨t,he,ht⟩ := this
    have e : filtered seg = t := by rw [filtered,he]; rfl
    rw [e]
    exact ⟨he,ht⟩
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp h.1
  cases b
  · refine ⟨nullStack seg,?_,.inr rfl⟩
    unfold Invalidate_Inaccessible_Data_Segment
    rw [hb]
    rfl
  · obtain ⟨d,hd⟩ := h.2 hb
    simp only [Invalidate_Inaccessible_Data_Segment,Is_Non_Conforming_Code_Segment,
      Is_Code_Segment,Is_Data_Segment,hb,hd,Runtime.readInitialized,
      Segment_Descriptor.S.partial,Segment_Descriptor.Code.partial,
      Segment_Descriptor.DPL.partial,Segment_Descriptor.Conforming.partial,
      readSlice_ofValue,pure_bind,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    split
    · exact ⟨nullStack seg,rfl,.inr rfl⟩
    · exact ⟨seg,rfl,.inl ⟨rfl,trivial⟩⟩

theorem ValidData.filtered (h : ValidData seg) : ValidData (RunNmi.filtered seg) := by
  rcases h.result.2 with ⟨e,_⟩|e
  · rw [e]; exact h
  · rw [e]; exact ⟨rfl,fun _ => ⟨0,rfl⟩⟩

theorem ValidData.based (h : ValidData seg) : ValidData (RunNmi.based seg) := by
  unfold RunNmi.based
  split
  · exact ⟨rfl,fun _ => ⟨_,rfl⟩⟩
  · exact h.filtered

theorem putBase (seg : Segment) (a : Addr) :
    Set_Segment_Base a (nullStack seg) = .ok (restored seg a) := by
  unfold Set_Segment_Base
  simp only [sliceInclusive_eq,bitSlice_get_bitVec,Int.reduceSub,Int.reduceAdd,Int.reduceToNat,
    nullStack,restored,Segment_Descriptor.setBase.partial,Descriptor_High.setBase_High.partial,
    ofValue_eq_mk,writeSlice_mk,pure_bind]
  rfl

private theorem get_part (x : Addr) (lo n : Nat) (v : BitVec n) (h : lo+n ≤ 64) :
    (Runtime.setSlice x lo n v).extractLsb' lo n = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb',decide_eq_true hi,Bool.true_and,
    getLsbD_setSlice _ _ _ _ _ (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

private theorem below_part (x : Addr) (lo n : Nat) (v : BitVec n)
    (k w : Nat) (h : k + w ≤ lo) (h' : lo ≤ 64) :
    (Runtime.setSlice x lo n v).extractLsb' k w = x.extractLsb' k w := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',
    getLsbD_setSlice _ _ _ _ _ (by omega),ite_eq_right (by omega)]

private theorem low_base (a : BitVec 32) :
    Segment_Descriptor.Base (Segment_Descriptor.setBase 0 a) = a := by
  unfold Segment_Descriptor.Base Segment_Descriptor.setBase
  rw [get_part _ _ _ _ (by decide),below_part _ _ _ _ 32 8 (by decide) (by decide),
    get_part _ _ _ _ (by decide),below_part _ _ _ _ 16 16 (by decide) (by decide),
    below_part _ _ _ _ 16 16 (by decide) (by decide),get_part _ _ _ _ (by decide)]
  bv_kernel

private theorem join_base (a : Addr) :
    Runtime.concatBits (leftSize := 32) (rightSize := 32)
      (a.extractLsb' 32 32) (a.extractLsb' 0 32) = a := by
  change BitVec.ofNat 64 (((a.extractLsb' 32 32).toNat <<< 32) +
    (a.extractLsb' 0 32).toNat) = a
  apply BitVec.eq_of_toNat_eq
  have lt := a.isLt
  simp only [BitVec.toNat_ofNat,BitVec.extractLsb',Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq,Nat.reducePow] at lt ⊢
  omega

theorem getBase (seg : Segment) (a : Addr) :
    Get_Segment_Base (restored seg a) = .ok a := by
  have hi : Descriptor_High.Base_High
      (Descriptor_High.setBase_High 0 ((a.extractLsb' 32 32).extractLsb' 0 32)) =
      a.extractLsb' 32 32 := by
    unfold Descriptor_High.Base_High Descriptor_High.setBase_High
    rw [get_part _ _ _ _ (by decide), BitVec.extractLsb'_eq_self]
  simp only [Get_Segment_Base,restored,Descriptor_High.Base_High.partial,
    Segment_Descriptor.Base.partial,readSlice_ofValue,pure_bind]
  change Except.ok (ε := Runtime.Error Empty)
    (Runtime.concatBits (leftSize := 32) (rightSize := 32)
      (Descriptor_High.Base_High
        (Descriptor_High.setBase_High 0 ((a.extractLsb' 32 32).extractLsb' 0 32)))
      (Segment_Descriptor.Base (Segment_Descriptor.setBase 0 (a.extractLsb' 0 32)))) = _
  rw [hi,low_base,join_base]

theorem readBase (h : ∃ a, Get_Segment_Base seg = .ok a) :
    Get_Segment_Base seg = .ok (oldBase seg) := by
  obtain ⟨a,he⟩ := h
  rw [oldBase,he]
  rfl

theorem base_eq (h : ValidData seg) (b : ∃ a, Get_Segment_Base seg = .ok a) :
    Get_Segment_Base (based seg) = Get_Segment_Base seg := by
  unfold based
  rcases h.result.2 with ⟨he,hv⟩|he
  · rw [he,hv,ite_eq_right (by decide)]
  · rw [he,ite_eq_left (show (nullStack seg).descriptor_valid = some false from rfl),getBase]
    exact (readBase b).symm

end Kernel.Proofs.Direct.RunNmi
