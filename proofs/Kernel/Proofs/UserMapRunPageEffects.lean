import Kernel.Proofs.UserMapRunPageInstall
import Kernel.Proofs.UserStateLeaf

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def offMap (s : Fin 16) (va sp p : Addr) :=
  ¬ Window (bottom sp).toNat 56 p ∧ ¬ Window (frameBase s va).toNat 4096 p ∧
    ¬ Window (pte s va).toNat 8 p ∧ ¬ Window (countAddr s).toNat 8 p

def updatedTable (s : Fin 16) (va : Addr) (m : Ram) :=
  if memLoad m (pte s va) 64 = 0 then insertPage s va m else m

structure PageEffects (s : Fin 16) (va sp : Addr) (m n : Ram) : Prop where
  frame : Frame (offMap s va sp) m n
  tables : Frame UserState.Protected (updatedTable s va m) n
  keep : ∀ p, (peek m p).isSome → (peek n p).isSome
  fresh : memLoad m (pte s va) 64 = 0 → Bytes n (frameBase s va).toNat 4096 (fun _ => 0)
  existing : memLoad m (pte s va) 64 ≠ 0 → Frame (fun p => ¬ Window (bottom sp).toNat 56 p) m n
  count : memLoad n (countAddr s) 64 = if memLoad m (pte s va) 64 = 0 then
    memLoad m (countAddr s) 64 + 1 else memLoad m (countAddr s) 64

variable {s : Fin 16} {va sp ret : Addr} {x y z : View} {m n : Ram}

theorem Small.frame_lo (h : Small va) (s : Fin 16) :
    47 * 2^30 ≤ (frameBase s va).toNat :=
  Nat.le_trans (c6iMetalLayout_slotBounds s).1 (h.frame_inside s).2.1

theorem Small.frame_hi (h : Small va) (s : Fin 16) :
    (frameBase s va).toNat + 4096 ≤ 2^38 :=
  Nat.le_trans (h.frame_inside s).2.2 (c6iMetalLayout_slotBounds s).2.1

theorem Small.pte_lo (h : Small va) (s : Fin 16) : 0x1a00000 ≤ (pte s va).toNat := by
  have := h.pte_nat s
  have := (BootPT.slot_bounds s).1
  omega

theorem PageZero.outside (a : PageZero s va sp x y) (h : MapCaller s va sp ret x) :
    Frame (fun p => ¬ Window (bottom sp).toNat 56 p ∧ ¬ Window (frameBase s va).toNat 4096 p)
      x.ram y.ram := by
  refine Frame.trans ((saveMap_frame h.area x).mono fun _ hp => hp.1) (a.frame.mono ?_)
  intro p hp
  exact ⟨hp.2,fun w => hp.1 ⟨w.1,by have := w.2; omega⟩⟩

theorem PageZero.saved (a : PageZero s va sp x y) (h : MapCaller s va sp ret x) :
    MapWords (bottom sp) ret x (installedPage s va y.ram) := by
  have := h.room
  have := h.hi
  have := h.bottom_nat
  have := count_nat s
  have := h.small.pte_lo s
  have := (h.small.pte_write s).1
  have := h.small.frame_lo s
  apply h.words.frame h.area
  unfold installedPage insertPage
  refine Frame.afterWrite _ _ _ ?_ (by omega) (fun p hp lo hi => by unfold saveArea at hp; omega)
  refine Frame.afterWrite _ _ _ ?_ (by omega) (fun p hp lo hi => by unfold saveArea at hp; omega)
  apply a.frame.mono
  intro p hp
  unfold saveArea at hp
  unfold HighCopy.offCall Window
  omega

theorem PageZero.effects (a : PageZero s va sp x y) (h : MapCaller s va sp ret x)
    (hole : memLoad x.ram (pte s va) 64 = 0) :
    PageEffects s va sp x.ram (installedPage s va y.ram) := by
  have := h.room
  have := h.hi
  have := h.bottom_nat
  have := count_nat s
  have := h.small.pte_lo s
  have := (h.small.pte_write s).1
  have := h.small.frame_lo s
  have := h.small.frame_hi s
  have before := a.outside h
  have prot : Frame UserState.Protected x.ram y.ram := by
    apply before.mono
    intro p hp
    unfold UserState.Protected BootPT.area Descriptors.Area at hp
    unfold Window
    omega
  have writes : Frame (fun p => ¬ Window (pte s va).toNat 8 p ∧
      ¬ Window (countAddr s).toNat 8 p) y.ram (installedPage s va y.ram) := by
    unfold installedPage insertPage
    refine Frame.afterWrite _ _ _ ?_ (by omega) fun _ hp l u => hp.2 ⟨l,u⟩
    exact Frame.afterWrite _ _ _ (Frame.refl _) (by omega) fun _ hp l u => hp.1 ⟨l,u⟩
  refine ⟨Frame.trans (before.mono fun _ hp => ⟨hp.1,hp.2.1⟩)
    (writes.mono fun _ hp => hp.2.2),?_,?_,?_,fun e => False.elim (e hole),?_⟩
  · rw [updatedTable,ite_eq_left hole]
    unfold installedPage insertPage
    refine Frame.afterWrite _ _ _ (prot.storeBoth _ _) (by omega) ?_
    intro p hp lo hi
    unfold UserState.Protected BootPT.area Descriptors.Area at hp
    omega
  · intro p hp
    unfold installedPage insertPage
    exact memStore_isSome _ _ _ p (memStore_isSome _ _ _ p (a.keep _ hp))
  · intro _
    exact a.cleared.frame writes (by omega) fun p hp => by unfold Window at hp ⊢; omega
  · have count : memLoad y.ram (countAddr s) 64 = memLoad x.ram (countAddr s) 64 := by
      apply before.load
      exact ⟨by omega,by omega,fun p l u => by unfold Window; omega⟩
    unfold installedPage insertPage
    rw [word64_at,read_past _ _ _ _ _ (by unfold Separate; omega),count,ite_eq_left hole]

theorem MapCaller.existing (h : MapCaller s va sp ret x)
    (yes : memLoad x.ram (pte s va) 64 ≠ 0) :
    PageEffects s va sp x.ram (saveMap (bottom sp) x) := by
  have := h.room
  have := h.hi
  have := h.bottom_nat
  have := count_nat s
  have saves := saveMap_frame h.area x
  refine ⟨saves.mono fun _ hp => hp.1,?_,saveMap_keep sp x,fun e => False.elim (yes e),
    fun _ => saves,?_⟩
  · rw [updatedTable,ite_eq_right yes]
    apply saves.mono
    intro p hp
    unfold UserState.Protected BootPT.area Descriptors.Area at hp
    unfold Window
    omega
  · rw [ite_eq_right yes]
    apply saves.load
    exact ⟨by omega,by omega,fun p l u => by unfold Window; omega⟩

end Kernel.Proofs.Direct.UserMap
