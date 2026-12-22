import Kernel.Proofs.UserImageRunRestore

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

def scratch := Window 0x123fe50 152
def outside (d : Fin 16) (p : Addr) : Prop :=
  ¬scratch p ∧ ¬UserMap.leaves d p ∧ ¬(c6iMetalLayout.slotRange d).contains p ∧
    ¬Window (counter d).toNat 8 p
def highArea (p : Addr) : Prop := 0x1a00000 ≤ p.toNat
def countedRam (s d : Fin 16) (m r : Ram) := memStore r (counter d) (mapped m s)

variable {s d : Fin 16} {x y z : View} {m r a b : Ram} {p : Addr} {l : LeafPos}

theorem high_word (l : LeafPos) (s : Fin 16) (i : Nat) (hi : i < 8) :
    highArea (l.addr s + BitVec.ofNat 64 i) := by
  have bound := l.addr_bounds s
  unfold highArea
  rw [addr_sum _ _ (by omega)]
  omega

theorem high_byte (l : LeafPos) (s : Fin 16) (i : Nat) (hi : i < l.size) :
    highArea (l.pa s + bump i) := by
  have bound := l.pa_bounds s
  unfold highArea bump
  rw [addr_sum _ _ (by omega)]
  omega

theorem Mirrored.frame (h : Mirrored s d a b l) (src : Frame highArea m a) (dst : Frame highArea b r) :
    Mirrored s d m r l := by
  have rev : Frame highArea a m := fun p hp => (src p hp).symm
  rcases h with ⟨zero,gone⟩ | ⟨present,word,copy⟩
  · exact .inl ⟨zero.frame rev (high_word l s),gone.frame dst (high_word l d)⟩
  · exact .inr ⟨present.frame rev (high_word l s),word.frame dst (high_word l d),
      fun i hi => (dst _ (high_byte l d i hi)).trans ((copy i hi).trans (src _ (high_byte l s i hi)))⟩

theorem Cloned.frame (h : Cloned s d a b) (src : Frame highArea m a) (dst : Frame highArea b r) :
    Cloned s d m r := by
  refine ⟨h.tree.frame (dst.mono ?_),h.backed.frame (dst.mono ?_),
    fun l => (h.leaves l).frame src dst⟩
  · intro p hp
    exact (UserState.pages_area d p hp).1
  · intro p hp
    have bound := UserState.slot_high (s := d) hp
    unfold highArea
    omega

theorem counter_write (s d : Fin 16) (m r : Ram) :
    Frame (fun q => ¬Window (counter d).toNat 8 q) r (countedRam s d m r) :=
  Frame.afterWrite _ _ _ (Frame.refl _) (by rw [counter_nat]; omega)
    fun _ hp lo hi => hp ⟨lo,hi⟩

theorem counted_high (s d : Fin 16) (m r : Ram) : Frame highArea r (countedRam s d m r) := by
  apply (counter_write s d m r).mono
  intro p hp
  unfold Window
  unfold highArea at hp
  rw [counter_nat]
  omega

theorem counted_stack (s d : Fin 16) (m r : Ram) : Frame restores r (countedRam s d m r) := by
  apply (counter_write s d m r).mono
  intro p hp
  unfold Window
  unfold restores Window at hp
  rw [counter_nat]
  omega

theorem unchanged_low (d : Fin 16) (lo : 0x123feb8 ≤ p.toNat ∨ p.toNat < 0x123fe50)
    (hi : p.toNat < 0x1a00000) : unchanged d p := by
  refine ⟨by unfold Window; omega,?_,?_⟩
  · intro leaf
    exact Nat.not_le_of_lt hi (UserState.pages_area d p (leaf_pages d p leaf)).1
  · intro hit
    have high := UserState.slot_high hit
    omega

theorem Passing.stack (p : Passing s d x y) (copy : LeavesCopied s d y z) :
    Frame restores (savedArgs x) z.ram := by
  have f := copy.frame
  rw [p.mem] at f
  refine (nested_restores x).trans (f.mono ?_)
  intro q hq
  unfold restores Window at hq
  exact unchanged_low d (by omega) (by omega)

theorem Passing.counter (p : Passing s d x y) (copy : LeavesCopied s d y z) :
    mapped z.ram s = mapped x.ram s := by
  have f := copy.frame
  rw [p.mem] at f
  have eq : Frame (Window (UserImage.counter s).toNat 8) x.ram z.ram := by
    refine ((nested_frame x).mono ?_).trans (f.mono ?_)
    · intro q hq
      unfold Window at hq ⊢
      rw [counter_nat] at hq
      omega
    · intro q hq
      unfold Window at hq
      rw [counter_nat] at hq
      exact unchanged_low d (by omega) (by omega)
  exact eq.load (a := UserImage.counter s) (n := 64)
    ⟨(counter_workspace s).1,(counter_workspace s).2.1,fun _ lo hi => ⟨lo,hi⟩⟩

theorem Passing.clone (p : Passing s d x y) (copy : LeavesCopied s d y z) :
    Cloned s d x.ram (countedRam s d x.ram z.ram) := by
  refine copy.clone.frame ?_ (counted_high _ _ _ _)
  rw [p.mem]
  apply (nested_frame x).mono
  intro q hq
  unfold highArea at hq
  unfold Window
  omega

theorem Passing.frame (p : Passing s d x y) (copy : LeavesCopied s d y z) :
    Frame (outside d) x.ram (countedRam s d x.ram z.ram) := by
  have f := copy.frame
  rw [p.mem] at f
  refine ((nested_frame x).mono ?_).trans ((f.mono ?_).trans
    ((counter_write _ _ _ _).mono fun _ hp => hp.2.2.2))
  · intro q hq
    apply mt _ hq.1
    unfold scratch Window
    omega
  · intro q hq
    refine ⟨?_,hq.2.1,hq.2.2.1⟩
    apply mt _ hq.1
    unfold scratch Window
    omega

theorem Passing.reject_frame (p : Passing s d x y) :
    Frame (fun q => ¬scratch q) x.ram (stored y) := by
  refine Frame.trans ?_ ((stored_frame y).mono ?_)
  · rw [p.mem]
    apply (nested_frame x).mono
    unfold scratch Window
    intros; omega
  · unfold scratch Window
    intros; omega

end Kernel.Proofs.Direct.UserImage
