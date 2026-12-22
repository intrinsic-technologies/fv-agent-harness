import Kernel.Proofs.RegistrySlots
import Kernel.Proofs.UserMapRunUnmap
import Kernel.Proofs.UserMapRunSmall

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Direct
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {m n : Ram} {a bp ret : Addr} {s t : Fin 16} {x y : View}

theorem leaf_bounds (h : UserMap.leaves s a) :
    (c6iMetalLayout.slotPml4 s).toNat + 0x3000 ≤ a.toNat ∧
    a.toNat < (c6iMetalLayout.slotPml4 s).toNat + 0x43000 := by
  have := (SlotMap.table_geometry s (p := 3) (by decide)).1
  unfold UserMap.leaves Window at h
  omega

theorem leaf_other (diff : t ≠ s) (hp : SlotInit.pages t a) : ¬ UserMap.leaves s a := by
  intro hit
  have := leaf_bounds hit
  have disj := c6iMetalLayout_slotTables.2.2.2.2.2 t s diff
  change (c6iMetalLayout.slotPml4 t).toNat + 0x48000 ≤ (c6iMetalLayout.slotPml4 s).toNat ∨
    (c6iMetalLayout.slotPml4 s).toNat + 0x48000 ≤ (c6iMetalLayout.slotPml4 t).toNat at disj
  unfold SlotInit.pages Window at hp
  omega

def outsideSlot (s : Fin 16) (p : Addr) : Prop :=
  slotBytes p ∧ ¬ UserMap.leaves s p ∧ ¬ (c6iMetalLayout.slotRange s).contains p

theorem outside_pages (diff : t ≠ s) (hp : SlotInit.pages t a) : outsideSlot s a :=
  let area : UserState.Protected a := .inl (UserState.pages_area t a hp)
  ⟨.inl area,leaf_other diff hp,fun hit => area.off_write s (.inl hit)⟩

theorem outside_bytes (diff : t ≠ s) (hp : (c6iMetalLayout.slotRange t).contains a) :
    outsideSlot s a := by
  refine ⟨.inr ⟨t,hp⟩,?_,?_⟩
  · intro hit
    have leaf : SlotModel.Leaf a := ⟨s,leaf_bounds hit⟩
    have := leaf.bounds
    have := UserState.slot_high hp
    omega
  · intro hit
    have disj := c6iMetalLayout_valid.slotsPairwiseDisjoint t s diff
    unfold PhysRange.disjoint at disj
    unfold PhysRange.contains at hit hp
    omega

theorem SlotMemory.replace (h : SlotMemory m) (tree : UserState.Tree n s)
    (backing : UserRun.SlotBacked n s) (keep : Frame (outsideSlot s) m n) : SlotMemory n := by
  have common : Frame SlotModel.Protected m n := by
    refine keep.mono fun p hp => ?_
    have area : UserState.Protected p := .inl hp.1
    exact ⟨.inl area,fun hit => hp.2 ⟨s,leaf_bounds hit⟩,fun hit => area.off_write s (.inl hit)⟩
  refine ⟨⟨h.image.boot.keep (common.mono fun _ => SlotModel.Protected.boot),
    BootPT.slots_keep h.image.devices (common.mono fun _ => SlotModel.Protected.devices),?_,
    h.image.installed.frame (keep.mono ?_)⟩,
    h.holes.frame (common.mono fun _ hp => hp.protected),?_⟩
  · intro i
    by_cases eq : i = s
    · subst i
      exact tree
    · exact (h.tree i).frame (keep.mono fun _ => outside_pages eq)
  · intro p hp
    have area : UserState.Protected p := .inr hp
    refine ⟨.inl area,?_,fun hit => area.off_write s (.inl hit)⟩
    intro hit
    have leaf : SlotModel.Leaf p := ⟨s,leaf_bounds hit⟩
    have := leaf.bounds
    unfold Descriptors.Area at hp
    omega
  · intro i
    by_cases eq : i = s
    · subst i
      exact backing
    · exact (h.backed i).frame (keep.mono fun _ => outside_bytes eq)

theorem SlotMemory.rebuild (h : SlotMemory m) (tree : UserState.Tree n s)
    (keep : Frame (fun p => slotBytes p ∧ ¬ UserMap.leaves s p) m n) : SlotMemory n := by
  refine h.replace tree ((h.backed s).frame ?_) (keep.mono fun _ hp => ⟨hp.1,hp.2.1⟩)
  refine keep.mono fun p hp => ⟨.inr ⟨s,hp⟩,fun hit => ?_⟩
  have leaf : SlotModel.Leaf p := ⟨s,leaf_bounds hit⟩
  have := leaf.bounds
  have := UserState.slot_high (s := s) hp
  omega

end Kernel.Proofs.Registry
