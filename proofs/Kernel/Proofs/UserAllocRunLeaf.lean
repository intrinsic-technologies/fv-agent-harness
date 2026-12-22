import Kernel.Proofs.UserAllocRunBounds
import Kernel.Proofs.UserAllocRunSlotCount
import Kernel.Proofs.UserMapRunReset
import Kernel.Proofs.UserStateLeaf

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable Kernel.Spec.Guarantees
open SlotMap
open Kernel.Proofs.Direct.UserMap (leaves countAddr count_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {s : Fin 16} {m n : Ram} {p : Nat} {j : Fin 512} {v : Addr}

def outside (s : Fin 16) (q : Addr) := ¬ leaves s q ∧ ¬ Window (countAddr s).toNat 8 q

def adjust (s : Fin 16) (f : Addr → Addr) (m : Ram) :=
  memStore m (countAddr s) (f (memLoad m (countAddr s) 64))

def changeLeaf (s : Fin 16) (p : Nat) (j : Fin 512) (v : Addr) (f : Addr → Addr) (m : Ram) :=
  adjust s f (memStore m (cell s p j) v)

theorem leaf_workspace (s : Fin 16) (lo : 3 ≤ p) (hi : p < 67) (j : Fin 512) :
    Inside Workspace (cell s p j) 8 := by
  have pos := cell_geometry s hi j
  have bounds := SlotInit.cell_valid s hi j
  refine ⟨bounds.1,bounds.2.1,fun q a b => .inr (.inr ⟨s,?_⟩)⟩
  omega

theorem counter_workspace (s : Fin 16) : Inside Workspace (countAddr s) 8 := by
  have addr := count_nat s
  exact ⟨by omega,by omega,fun q a b => .inl ⟨by omega,by omega⟩⟩

theorem counter_frame (s : Fin 16) (f : Addr → Addr) (m : Ram) :
    Frame UserState.Protected m (adjust s f m) := by
  have cnt := count_nat s
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro q h a b
  unfold UserState.Protected BootPT.area Descriptors.Area at h
  omega

theorem outside_kept (s : Fin 16) {q} (h : Direct.UserAlloc.kept s q) : outside s q := by
  obtain ⟨_,count,leaf,_⟩ := h
  unfold outside leaves
  rw [(table_geometry s (p := 3) (by decide)).1,count_nat]
  unfold Window at *
  omega

theorem leaf_frame (s : Fin 16) (lo : 3 ≤ p) (hi : p < 67) (j : Fin 512)
    (v : Addr) (f : Addr → Addr) (m : Ram) :
    Frame (outside s) m (changeLeaf s p j v f m) := by
  have cnt := count_nat s
  have pos := cell_geometry s hi j
  have base := (table_geometry s (p := 3) (by decide)).1
  refine Frame.afterWrite _ (countAddr s) _ ?_ (by omega) (fun _ h a b => h.2 ⟨a,b⟩)
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro q h a b
  apply h.1
  unfold leaves Window
  omega

structure Updated (s : Fin 16) (p : Nat) (j : Fin 512) (v : Addr)
    (f : Addr → Addr) (m n : Ram) : Prop where
  exact_mem : n = changeLeaf s p j v f m
  word : WordAt n (cell s p j) v
  count : WordAt n (countAddr s) (f (memLoad m (countAddr s) 64))
  frame : Frame (outside s) m n
  image : UserState.Image m → UserState.Image n

theorem updated (lo : 3 ≤ p) (hi : p < 67) (ok : UserState.LeafWord s p j v)
    (f : Addr → Addr) (m : Ram) :
    Updated s p j v f m (changeLeaf s p j v f m) := by
  have pos := cell_geometry s hi j
  have root := (BootPT.slot_bounds s).1
  have cnt := count_nat s
  have read : memLoad (memStore m (cell s p j) v) (countAddr s) 64 =
      memLoad m (countAddr s) 64 := read_past _ _ _ _ _ (by unfold Separate; omega)
  refine ⟨rfl,?_,?_,leaf_frame s lo hi j v f m,?_⟩
  · unfold changeLeaf adjust
    rw [read]
    exact (WordAt.write m (cell s p j) v).past (countAddr s)
      (f (memLoad m (countAddr s) 64)) (by unfold Separate; omega)
  · unfold changeLeaf adjust
    rw [read]
    exact WordAt.write _ _ _
  · intro image
    exact (image.write_leaf lo hi ok).frame (counter_frame s f _)

theorem cleared (s : Fin 16) (lo : 3 ≤ p) (hi : p < 67) (j : Fin 512)
    (f : Addr → Addr) (m : Ram) :
    Updated s p j 0 f m (changeLeaf s p j 0 f m) :=
  updated lo hi (.inl rfl) f m

theorem installed (s : Fin 16) {d : Nat} (hd : d < 32) (j : Fin 512)
    (fit : offset2M d j + hugePageSize ≤ hugeBytes s) (f : Addr → Addr) (m : Ram) :
    Updated s (35+d) j (base2M s d j ||| 0xe7) f m
      (changeLeaf s (35+d) j (base2M s d j ||| 0xe7) f m) := by
  apply updated (by omega) (by omega)
  right
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  exact ⟨fit,rfl⟩

end Kernel.Proofs.Direct.SlotModel.UserAlloc
