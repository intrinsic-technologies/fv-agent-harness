import Kernel.Proofs.UserAccessOrdinary

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

private theorem untouched (x : Addr) (lo n : Nat) (v : BitVec n) (k w : Nat)
    (inBounds : k + w ≤ 64) (disjoint : k + w ≤ lo ∨ lo + n ≤ k) :
    (Runtime.setSlice x lo n v).extractLsb' k w = x.extractLsb' k w := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',
    getLsbD_setSlice _ _ _ _ _ (by omega),ite_eq_right (by omega)]

private theorem keepSlice (d : Runtime.InitializedBits 64) (lo n : Int)
    (v : Runtime.Bits n) (k w : Int) (inBounds : k.toNat + w.toNat ≤ 64)
    (disjoint : k.toNat + w.toNat ≤ lo.toNat ∨ lo.toNat + n.toNat ≤ k.toNat) :
    ((d.writeSlice lo n v).readSlice k w : Except (Runtime.Error Empty) _) = d.readSlice k w := by
  cases d with
  | mk p u =>
    simp only [writeSlice_mk,Runtime.InitializedBits.readSlice,bitSlice_get_bitVec,
      untouched p _ _ v _ _ inBounds disjoint,untouched u _ _ 0 _ _ inBounds disjoint]

private theorem baseSlice {seg t : Segment} {v : Addr} (set : Set_Segment_Base v seg = .ok t)
    (k w : Int) (lo : 40 ≤ k.toNat) (hi : k.toNat + w.toNat ≤ 45) :
    (t.descriptor.readSlice k w : Except (Runtime.Error Empty) _) = seg.descriptor.readSlice k w := by
  obtain ⟨a,b,c,eq⟩ : ∃ (a : Runtime.Bits 16) (b c : Runtime.Bits 8),
      t.descriptor = ((seg.descriptor.writeSlice 16 16 a).writeSlice 32 8 b).writeSlice 56 8 c := by
    unfold Set_Segment_Base Segment_Descriptor.setBase.partial Descriptor_High.setBase_High.partial at set
    simp only [pure_bind] at set
    cases set
    exact ⟨_,_,_,rfl⟩
  rw [eq,keepSlice _ 56 8 _ _ _ (by omega) (.inl (by omega)),
    keepSlice _ 32 8 _ _ _ (by omega) (.inr (by omega)),
    keepSlice _ 16 16 _ _ _ (by omega) (.inr (by omega))]

theorem Ordinary.setBase {seg t : Segment} {v : Addr} (h : Ordinary seg)
    (set : Set_Segment_Base v seg = .ok t) : Ordinary t := by
  have valid : t.descriptor_valid = seg.descriptor_valid := by
    unfold Set_Segment_Base Segment_Descriptor.setBase.partial Descriptor_High.setBase_High.partial at set
    simp only [pure_bind] at set
    cases set
    rfl
  have s := baseSlice set 44 1 (by decide) (by decide)
  have code := baseSlice set 43 1 (by decide) (by decide)
  have conf := baseSlice set 42 1 (by decide) (by decide)
  have typ := baseSlice set 40 4 (by decide) (by decide)
  constructor
  · rw [← h.system]
    unfold Is_System_Segment Segment_Descriptor.S.partial
    rw [s,valid]
  · rw [← h.task]
    unfold Is_Task_Segment Get_Segment_Type Is_Conforming_Code_Segment
      Is_Non_Conforming_Code_Segment Is_Data_Segment Is_Code_Segment
      Segment_Descriptor.S.partial Segment_Descriptor.Code.partial
      Segment_Descriptor.Conforming.partial Segment_Descriptor.«Type».partial
    rw [s,code,conf,typ]

end Kernel.Proofs.Direct.UserAccess
