import Kernel.Proofs.DescriptorsTables
import Kernel.Proofs.PagingExit
import Kernel.Proofs.SlotUcBranch

namespace Kernel.Proofs.Direct.UserState
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open SlotMap

def header (s : Fin 16) : SlotInit.Image := initialWord s 0x1a02023 SlotInit.shared

def LeafWord (s : Fin 16) (p : Nat) (i : Fin 512) (x : Addr) : Prop :=
  x = 0 ∨ (if p < 35 then x = base4K s (p-3) i ||| 0x67
    else offset2M (p-35) i + hugePageSize ≤ hugeBytes s ∧
      x = base2M s (p-35) i ||| 0xe7)

def Word (s : Fin 16) (p : Nat) (i : Fin 512) (x : Addr) : Prop :=
  if p < 3 then x = header s p i else LeafWord s p i x

def Tree (m : Ram) (s : Fin 16) : Prop :=
  ∀ p, p < 67 → ∀ i, ∃ x, WordAt m (cell s p i) x ∧ Word s p i x

structure Image (m : Ram) : Prop where
  boot : BootPT.Ready m
  devices : UcWalk.Slots m
  slots : ∀ s, Tree m s
  installed : Descriptors.Installed m

variable {m n : Ram} {s : Fin 16} {p : Nat} {i : Fin 512} {x : Addr}

theorem Tree.of_installed (h : SlotInit.Installed s m) : Tree m s := by
  intro p hp i
  refine ⟨_,h p hp i,?_⟩
  unfold Word
  split
  · rfl
  · left
    simp [initialWord,nextPage,show p ≠ 0 by omega,show p ≠ 1 by omega,show p ≠ 2 by omega]

theorem Image.of_tables (t : Paging.Tables m) (d : Descriptors.Installed m) : Image m :=
  ⟨t.boot,t.devices,fun s => Tree.of_installed (t.slots s),d⟩

theorem Word.allowed (h : Word s p i x) : Allowed s p i x := by
  unfold Word at h
  unfold Allowed
  split
  · rename_i hp
    rw [ite_eq_left hp] at h
    rw [h,header,initialWord]
    cases nextPage p i with
    | some => rfl
    | none =>
      dsimp only
      split
      · rfl
      · split
        · unfold SlotInit.shared
          split
          · rfl
          · split <;> rfl
        · rfl
  · rename_i hp
    rw [ite_eq_right hp] at h
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr h

theorem Tree.word (h : Tree m s) (hp : p < 67) (i : Fin 512) :
    WordAt m (cell s p i) (SlotMap.entry m s p i) ∧ Word s p i (SlotMap.entry m s p i) := by
  obtain ⟨x,hx,ok⟩ := h p hp i
  unfold SlotMap.entry
  rw [hx.value]
  exact ⟨hx,ok⟩

theorem Tree.holds (h : Tree m s) : Holds m s :=
  fun _ hp i => (h.word hp i).2.allowed

theorem Tree.head (h : Tree m s) (hp : p < 3) (i : Fin 512) :
    WordAt m (cell s p i) (header s p i) := by
  obtain ⟨x,hx,ok⟩ := h p (by omega) i
  rw [Word,ite_eq_left hp] at ok
  exact ok ▸ hx

theorem Tree.supervisor (h : Tree m s) : SlotSupervisor.Branch m s :=
  ⟨h.head (p := 0) (by decide) 0,h.head (p := 1) (by decide) 0⟩

theorem Tree.mmio (h : Tree m s) : SlotUc.Branch m s :=
  ⟨h.head (p := 0) (by decide) 0,h.head (p := 1) (by decide) 2,h.head (p := 1) (by decide) 3⟩

theorem Tree.frame (h : Tree m s) (hf : Frame (SlotInit.pages s) m n) : Tree n s := by
  intro p hp i
  obtain ⟨x,hx,ok⟩ := h p hp i
  exact ⟨x,hx.frame hf (SlotInit.cell_inside s hp i).byte,ok⟩

theorem pages_area (s : Fin 16) (a : Addr) (ha : SlotInit.pages s a) : BootPT.area a := by
  obtain ⟨lo,hi⟩ := BootPT.slot_bounds s
  change (c6iMetalLayout.slotPml4 s).toNat + 0x48000 ≤ _ at hi
  unfold SlotInit.pages Window at ha
  unfold BootPT.area
  omega

def Protected (p : Addr) : Prop := BootPT.area p ∨ Descriptors.Area p

theorem Image.frame (h : Image m) (hf : Frame Protected m n) : Image n := by
  have tbl : Frame BootPT.area m n := hf.mono fun _ hp => .inl hp
  exact ⟨h.boot.frame tbl,h.devices.frame tbl,
    fun s => (h.slots s).frame (tbl.mono (pages_area s)),h.installed.frame (hf.mono fun _ hp => .inr hp)⟩

end Kernel.Proofs.Direct.UserState
