import Kernel.Proofs.UserImageRunMapHuge
import Kernel.Proofs.UserImageRunValue
import Kernel.Proofs.UserMapRunAccess
import Kernel.Proofs.HighCopyPosition

namespace Kernel.Proofs.Direct.SlotModel.UserImage
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable Kernel.Spec.Elf SlotMap
open Kernel.Proofs.Direct.UserMap (Small Large LargeMapped largeBase largeIndex pte pde
  count_nat translatePA translate_frame translate_iff byte_window)
open Kernel.Proofs.Direct.UserAlloc (cursor2M cursor2M_nat kept)
open Kernel.Proofs.Direct.UserImage (hugePages hugePages_bound flat flat_cell large_fit
  large_base slot_outside byte2M_iff)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s t : Fin 16} {i : Nat} {m n : Ram} {v pa : Addr} {wr : Bool}

theorem huge_page_iff (hi : i < hugePages s) :
    v.toNat / hugePageSize = (cursor2M i).toNat / hugePageSize ↔
    Large s v ∧ largeIndex v = i := by
  have lim := Nat.lt_of_lt_of_le hi (hugePages_bound s)
  rw [cursor2M_nat (by omega)]
  unfold Large largeIndex hugeVaBase hugePageSize
  omega

theorem huge_pde (s : Fin 16) (v : Addr) :
    pde s v = flat s 35 (largeIndex v) := by
  rw [flat_cell]
  rfl

theorem HugeEffects.mapped (h : HugeEffects s i m n) (ix : largeIndex v = i) :
    LargeMapped n s v := by
  unfold LargeMapped
  rw [huge_pde,show largeBase s v = hugeBase s (largeIndex v) from rfl,ix]
  exact h.word

theorem offHuge.small (hi : i < hugePages s) (q : Small v) :
    Inside (offHuge s i) (pte s v) 8 := by
  have area := q.pte_area s
  have pos := q.pte_nat s
  have loc := hugeEntry s (Nat.lt_of_lt_of_le hi (hugePages_bound s))
  have high := (hugeSlice hi).high.lo
  refine ⟨area.1,area.2.1,?_⟩
  intro p lo up
  have b := UserState.pages_area s p (area.2.2 p lo up)
  unfold BootPT.area at b
  unfold Small at q
  unfold offHuge
  rw [count_nat]
  unfold Window
  omega

theorem HugeEffects.translate (h : HugeEffects s i m n) (hi : i < hugePages s) (t : Fin 16)
    (v : Addr) : translatePA n t v =
    if t = s ∧ v.toNat / hugePageSize = (cursor2M i).toNat / hugePageSize
    then hugeBase s i + bump (v.toNat % hugePageSize) else translatePA m t v := by
  by_cases eq : t = s
  · subst t
    by_cases same : v.toNat / hugePageSize = (cursor2M i).toNat / hugePageSize
    · obtain ⟨big,ix⟩ := (huge_page_iff hi).mp same
      rw [ite_eq_left ⟨rfl,same⟩,translatePA,ite_eq_right big.not_small,ite_eq_left big,
        ite_eq_right (h.mapped ix).present,show largeBase s v = hugeBase s (largeIndex v) from rfl,ix]
    rw [ite_eq_right (fun h => same h.2)]
    unfold translatePA
    by_cases small : Small v
    · rw [ite_eq_left small,ite_eq_left small,h.outside.load (n := 64) (offHuge.small hi small)]
    rw [ite_eq_right small,ite_eq_right small]
    by_cases big : Large s v
    · have ne : i ≠ largeIndex v := fun e => same ((huge_page_iff hi).mpr ⟨big,e.symm⟩)
      have bound := Nat.lt_of_lt_of_le big.2 (hugePages_bound s)
      rw [ite_eq_left big,ite_eq_left big,huge_pde,
        h.outside.load (n := 64) (offHuge.other hi bound ne)]
    rw [ite_eq_right big,ite_eq_right big]
  · rw [ite_eq_right (fun e => eq e.1)]
    exact (translate_frame v (h.outside.mono (fun _ hp =>
      offHuge.kept hi (kept.other_tree (Ne.symm eq) hp)))).1

theorem huge_hit (hi : i < hugePages s) (tree : UserState.Tree m t)
    (hit : userByteAddress m t v.toNat wr pa) (overlap : Window (hugeBase s i).toNat hugePageSize pa) :
    t = s ∧ v.toNat / hugePageSize = (cursor2M i).toNat / hugePageSize := by
  have eq : t = s := by
    apply Classical.byContradiction
    exact fun diff => slot_outside diff (userByteAddress_in_slot hit) ((hugeSlice hi).member overlap)
  subst t
  refine ⟨rfl,?_⟩
  have lim := Nat.lt_of_lt_of_le hi (hugePages_bound s)
  rw [cursor2M_nat (by omega)]
  have loc := (base2M_geometry s ((large_fit s i).mpr hi)).1
  rw [offset2M,Direct.UserImage.index_eq] at loc
  have addr := Direct.HighCopy.position tree.holds hit
  change (base2M s (i/512) (Direct.UserImage.col i)).toNat ≤ pa.toNat ∧
    pa.toNat < (base2M s (i/512) (Direct.UserImage.col i)).toNat + hugePageSize at overlap
  rcases byte_window hit with small | big
  · unfold Small at small
    rw [ite_eq_left (show v.toNat < hugeVaBase by unfold hugeVaBase; omega)] at addr
    unfold USER_VA_BASE at addr
    unfold hugePageSize userWindowSize at *
    omega
  · rw [ite_eq_right (Nat.not_lt.mpr big.1)] at addr
    have lo := big.1
    unfold hugeVaBase at addr lo
    unfold hugePageSize at *
    omega

theorem HugeEffects.other_value (h : HugeEffects s i m n) (hi : i < hugePages s)
    (tree : UserState.Tree m t)
    (other : ¬ (t = s ∧ v.toNat / hugePageSize = (cursor2M i).toNat / hugePageSize)) (u : UInt8) :
    userMappedByte n v.toNat u t ↔ userMappedByte m v.toNat u t := by
  have access (wr : Bool) (p : Addr) :
      userByteAddress n t v.toNat wr p ↔ userByteAddress m t v.toNat wr p := by
    rw [translate_iff (h.image.slots t),translate_iff tree,h.translate hi,ite_eq_right other]
  have read {wr : Bool} {p : Addr} (hit : userByteAddress m t v.toNat wr p) :
      peek n p = peek m p := by
    have high := (UserState.slot_high (userByteAddress_in_slot hit)).1
    have out := offHugeUpdate.high hi (p := p) (by omega)
    exact h.outside p ⟨by unfold Window; omega,fun overlap => other (huge_hit hi tree hit overlap),out⟩
  constructor
  · rintro ⟨wr,p,hit,byte⟩
    have old := (access wr p).mp hit
    exact ⟨wr,p,old,(read old).symm.trans byte⟩
  · rintro ⟨wr,p,hit,byte⟩
    exact ⟨wr,p,(access wr p).mpr hit,(read hit).trans byte⟩

theorem HugeEffects.new_value (h : HugeEffects s i m n) (hi : i < hugePages s)
    (hole : UserAlloc.emptyAt m s 35 i = true)
    (same : v.toNat / hugePageSize = (cursor2M i).toNat / hugePageSize) (u : UInt8) :
    userMappedByte n v.toNat u s ↔ u = 0 := by
  obtain ⟨big,ix⟩ := (huge_page_iff hi).mp same
  have w := Direct.UserCopy.Leaf.large_walk big (h.mapped ix) (h.image.slots s).holds
  have rd := h.cleared hole (v.toNat % hugePageSize) (Nat.mod_lt _ (by decide))
  simp only [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] at rd
  rw [byte2M_iff w big.inside,and_iff_right (Direct.UserCopy.Leaf.large_range big),
    show largeBase s v = hugeBase s (largeIndex v) from rfl,ix,bump,rd,Option.some.injEq,eq_comm]

end Kernel.Proofs.Direct.SlotModel.UserImage
