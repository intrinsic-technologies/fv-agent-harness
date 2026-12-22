import Kernel.Proofs.UserImageRunBegin
import Kernel.Proofs.UserImageRunMirror
import Kernel.Proofs.UserImageRunSmallCall

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open UserRun (SlotBacked)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def stable (d : Fin 16) (p : Addr) : Prop :=
  ¬Window 0x123fe50 56 p ∧ ¬UserMap.leaves d p ∧ ¬(c6iMetalLayout.slotRange d).contains p

def locals := Window 0x123fe60 40

structure Progress (s d : Fin 16) (x : View) (anchor : Ram) (i : Nat) (r : Ram) : Prop where
  frame : Frame (stable d) (stored x) r
  stack : Frame locals anchor r
  tree : UserState.Tree r d
  backed : SlotBacked r d
  done : ∀ e : LeafPos, e.rank < i → Mirrored s d x.ram r e

variable {s d : Fin 16} {x : View} {l : LeafPos} {i : Nat} {m r t : Ram} {v : Addr}

theorem leaf_pages (d : Fin 16) (p : Addr) (h : UserMap.leaves d p) : SlotInit.pages d p := by
  have pos := (table_geometry d (p := 3) (by decide)).1
  unfold UserMap.leaves Window at h
  unfold SlotInit.pages Window
  omega

theorem local_stores (s d : Fin 16) (m : Ram) :
    Frame (fun p => ¬Window 0x123fe70 24 p) m
      (memStore (pointers s d m) 0x123fe78 (c6iMetalLayout.slotBase d)) := by
  direct_frame [pointers]

theorem Progress.start (s : Fin 16) (tree : UserState.Tree x.ram d) (back : SlotBacked x.ram d) :
    Progress s d x (savedSmall s d x) 0 (savedSmall s d x) := by
  have f : Frame (fun p => ¬Window 0x123fe70 24 p) (stored x) (savedSmall s d x) :=
    local_stores s d (stored x)
  have all := savedSmall_frame s d x
  refine ⟨f.mono ?_,Frame.refl _,tree.frame (all.mono ?_),back.frame (all.mono ?_),
    fun _ h => by omega⟩
  · intro p hp
    apply mt _ hp.1
    unfold Window
    omega
  · intro p hp
    have area := UserState.pages_area d p hp
    unfold BootPT.area at area
    unfold Window
    omega
  · intro p hp
    have hi := UserState.slot_high (s := d) hp
    unfold Window
    omega

theorem Progress.source (h : Progress s d x m i r) (ne : s ≠ d) :
    Frame (c6iMetalLayout.slotRange s).contains x.ram r := by
  refine ((stored_frame x).mono ?_).trans (h.frame.mono ?_)
  · intro p hp
    have hi := UserState.slot_high hp
    unfold Window
    omega
  · intro p hp
    have hi := UserState.slot_high hp
    refine ⟨by unfold Window; omega,?_,slot_outside ne hp⟩
    intro leaf
    have area := UserState.pages_area _ _ (leaf_pages _ _ leaf)
    unfold BootPT.area at area
    omega

theorem Progress.source_tables (h : Progress s d x m i r) (ne : s ≠ d) :
    Frame (SlotInit.pages s) x.ram r := by
  refine (stored_pages x s).trans (h.frame.mono ?_)
  intro p hp
  have area := UserState.pages_area _ _ hp
  unfold BootPT.area at area
  refine ⟨by unfold Window; omega,fun leaf => Paging.disjoint ne hp (leaf_pages _ _ leaf),?_⟩
  intro hit
  have hi := UserState.slot_high hit
  omega

theorem Progress.read (h : Progress s d x m i r) (ne : s ≠ d) (l : LeafPos)
    (word : WordAt x.ram (l.addr s) v) : WordAt r (l.addr s) v :=
  word.frame (h.source_tables ne) (flat_inside s l.tablePage l.valid).byte

theorem Progress.return_stack (h : Progress s d x m i r) :
    Frame (Window 0x123fe88 56) (stored x) r := by
  apply h.frame.mono
  intro p hp
  unfold Window at hp
  refine ⟨by unfold Window; omega,?_,?_⟩
  · intro leaf
    have area := UserState.pages_area _ _ (leaf_pages _ _ leaf)
    unfold BootPT.area at area
    omega
  · intro hit
    have hi := UserState.slot_high hit
    omega

theorem LeafPos.locals_safe (l : LeafPos) (d : Fin 16) (p : Addr) (h : locals p) :
    l.except d p := by
  have low := l.addr_bounds d
  have high := l.pa_bounds d
  unfold locals Window at h
  unfold except untouched Window
  omega

theorem Progress.update (h : Progress s d x m l.rank r)
    (hf : Frame (stable d) r t) (cur : Frame (l.except d) r t)
    (tree : UserState.Tree t d) (back : SlotBacked t d) : Progress s d x m l.rank t :=
  ⟨h.frame.trans hf,h.stack.trans (cur.mono (l.locals_safe d)),tree,back,
    fun e he => (h.done e he).keep he cur⟩

theorem LeafPos.store_slots (l : LeafPos) (s d : Fin 16) (r : Ram) (v : Addr) :
    Frame (c6iMetalLayout.slotRange s).contains r (memStore r (l.addr d) v) := by
  have bound := l.addr_bounds d
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp _ up
  have hi := UserState.slot_high hp
  omega

theorem Progress.store (h : Progress s d x m l.rank r) (v : Addr)
    (tree : UserState.Tree (memStore r (l.addr d) v) d) :
    Progress s d x m l.rank (memStore r (l.addr d) v) := by
  have bound := l.addr_bounds d
  refine h.update ?_ ?_ tree (h.backed.frame (l.store_slots d d r v))
  · exact Frame.afterWrite _ _ _ (Frame.refl _) (by omega)
      fun p hp lo hi => hp.2.1 ((l.inside d).2.2 p lo hi)
  · exact Frame.afterWrite _ _ _ (Frame.refl _) (by omega)
      fun _ hp lo hi => hp.1 ⟨lo,hi⟩

theorem Progress.clear (h : Progress s d x m l.rank r) :
    Progress s d x m l.rank (clearAt r d l.root l.index) :=
  h.store 0 (clear_leaf h.tree l.tablePage l.valid)

theorem Progress.transfer (h : Progress s d x m l.rank r) (ne : s ≠ d)
    (src : Slice s (l.pa s) l.size) (dst : Slice d (l.pa d) l.size)
    (parent : SlotBacked x.ram s) (copy : Transfer (l.pa d) (l.pa s) l.size r t) :
    Progress s d x m l.rank t := by
  refine h.update (copy.frame.mono ?_) (copy.frame.mono fun _ hp => hp.2)
    (h.tree.frame (copy.tables dst d)) (copy.backed src (parent.frame (h.source ne)) h.backed)
  intro p hp
  refine ⟨?_,fun hit => hp.2.2 (dst.member hit)⟩
  apply mt _ hp.1
  unfold Window
  omega

theorem Progress.advance (h : Progress s d x m l.rank r) (new : Mirrored s d x.ram r l) :
    Progress s d x m (l.rank+1) r := by
  refine ⟨h.frame,h.stack,h.tree,h.backed,?_⟩
  intro e he
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ he) with eq | lt
  · exact (LeafPos.same eq).symm ▸ new
  · exact h.done e lt

theorem Progress.hole (h : Progress s d x m l.rank r) (zero : WordAt x.ram (l.addr s) 0) :
    Progress s d x m (l.rank+1) (clearAt r d l.root l.index) :=
  h.clear.advance (.inl ⟨zero,WordAt.write _ _ _⟩)

theorem Progress.install (h : Progress s d x m l.rank r) (ne : s ≠ d)
    (src : Slice s (l.pa s) l.size) (dst : Slice d (l.pa d) l.size)
    (parent : SlotBacked x.ram s) (word : WordAt x.ram (l.addr s) (l.value s))
    (copy : Transfer (l.pa d) (l.pa s) l.size r t)
    (tree : UserState.Tree t d → UserState.Tree (memStore t (l.addr d) (l.value d)) d) :
    Progress s d x m (l.rank+1) (memStore t (l.addr d) (l.value d)) := by
  have post := h.transfer ne src dst parent copy
  refine (post.store _ (tree post.tree)).advance (.inr ⟨word,WordAt.write _ _ _,?_⟩)
  intro j hj
  exact ((l.store_slots d d t (l.value d)) _ (dst.byte hj)).trans
    ((copy.copied j hj).trans (h.source ne _ (src.byte hj)))

end Kernel.Proofs.Direct.UserImage
