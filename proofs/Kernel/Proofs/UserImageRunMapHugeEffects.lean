import Kernel.Proofs.UserImageRunMapHugeReturn
import Kernel.Proofs.UserImageRunTransfer
import Kernel.Proofs.UserImageRunPreflight
import Kernel.Proofs.UserImageRunMapHugePrepare

namespace Kernel.Proofs.Direct.SlotModel.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.PageTable SlotMap
open Kernel.Proofs.Direct.UserMap (countAddr count_nat LayoutWords layoutArea)
open Kernel.Proofs.Direct.UserImage (Slice large_base large_slice large_leaf low_byte
  col hugePages hugePages_bound flat flat_cell flat_inside)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def offHuge (s : Fin 16) (i : Nat) (p : Addr) :=
  ¬ Window 0x123fe70 72 p ∧ ¬ Window (hugeBase s i).toNat hugePageSize p ∧
  ¬ Window (flat s 35 i).toNat 8 p ∧ ¬ Window (countAddr s).toNat 8 p

def offHugeUpdate (s : Fin 16) (i : Nat) (p : Addr) :=
  ¬ Window (flat s 35 i).toNat 8 p ∧ ¬ Window (countAddr s).toNat 8 p

structure HugeEffects (s : Fin 16) (i : Nat) (m n : Ram) : Prop where
  image : UserState.Image n
  back : UserRun.SlotBacked n s
  outside : Frame (offHuge s i) m n
  word : WordAt n (flat s 35 i) (hugeBase s i ||| 0xe7)
  count : memLoad n (countAddr s) 64 = if UserAlloc.emptyAt m s 35 i then
    UserAlloc.install2M (memLoad m (countAddr s) 64) else memLoad m (countAddr s) 64
  cleared : UserAlloc.emptyAt m s 35 i = true →
    Bytes n (hugeBase s i).toNat hugePageSize (fun _ => 0)

variable {s : Fin 16} {i j : Nat} {x y z : View} {m n : Ram} {p : Addr}

theorem hugeSlice (hi : i < hugePages s) : Slice s (hugeBase s i) hugePageSize := by
  unfold hugeBase
  rw [← large_base]
  exact large_slice s hi

theorem hugeEntry (s : Fin 16) (hi : i < 16384) :
    (flat s 35 i).toNat = (c6iMetalLayout.slotPml4 s).toNat + 35*4096 + 8*i ∧
    0x1c10000 ≤ (flat s 35 i).toNat ∧ (flat s 35 i).toNat + 8 ≤ 0x2090000 := by
  have pos := cell_geometry s (p := 35+i/512) (by omega) (col i)
  have := (BootPT.slot_bounds s).1
  have := Direct.UserImage.index_eq i
  rw [flat_cell]
  omega

theorem offHuge.kept (hi : i < hugePages s) (h : Direct.UserAlloc.kept s p) :
    offHuge s i p := by
  obtain ⟨stack,cnt,leaf,page⟩ := h
  have lim := Nat.lt_of_lt_of_le hi (hugePages_bound s)
  have pos := hugeEntry s lim
  refine ⟨?_,fun hp => page ((hugeSlice hi).member hp),?_,?_⟩
  · unfold Window at *; omega
  · unfold Window at *; omega
  · rw [count_nat]; unfold Window at *; omega

theorem offHuge.above (hi : i < hugePages s) (h : Window 0x123fec0 0x140 p) :
    offHuge s i p := by
  have loc := hugeEntry s (Nat.lt_of_lt_of_le hi (hugePages_bound s))
  have high := (hugeSlice hi).high.lo
  unfold offHuge
  rw [count_nat]
  unfold Window at *
  omega

theorem offHuge.other (hi : i < hugePages s) (hj : j < 16384) (ne : i ≠ j) :
    Inside (offHuge s i) (flat s 35 j) 8 := by
  have loc := hugeEntry s (Nat.lt_of_lt_of_le hi (hugePages_bound s))
  have high := (hugeSlice hi).high.lo
  have other := hugeEntry s hj
  refine ⟨by omega,by omega,?_⟩
  intro q lo up
  unfold offHuge
  rw [count_nat]
  unfold Window
  omega

theorem offHugeUpdate.low (hi : i < hugePages s) (lo : 0x123fe88 ≤ p.toNat)
    (up : p.toNat < 0x1240000) : offHugeUpdate s i p := by
  have loc := hugeEntry s (Nat.lt_of_lt_of_le hi (hugePages_bound s))
  unfold offHugeUpdate
  rw [count_nat]
  unfold Window
  omega

theorem offHugeUpdate.high (hi : i < hugePages s) (hp : 2^32 ≤ p.toNat) :
    offHugeUpdate s i p := by
  have loc := hugeEntry s (Nat.lt_of_lt_of_le hi (hugePages_bound s))
  unfold offHugeUpdate
  rw [count_nat]
  unfold Window
  omega

abbrev HugeUpdate (s : Fin 16) (i : Nat) :=
  UserAlloc.Updated s (35+i/512) (col i) (hugeBase s i ||| 0xe7) UserAlloc.install2M

theorem hugeUpdate_frame (hi : i < hugePages s) (a : HugeUpdate s i m n) :
    Frame (offHugeUpdate s i) m n := by
  have loc := hugeEntry s (Nat.lt_of_lt_of_le hi (hugePages_bound s))
  have cnt := count_nat s
  rw [a.exact_mem]
  unfold UserAlloc.changeLeaf UserAlloc.adjust
  rw [← flat_cell]
  refine Frame.afterWrite _ _ _ ?_ (by omega) (fun _ h lo up => h.2 ⟨lo,up⟩)
  exact Frame.afterWrite _ _ _ (Frame.refl _) (by omega) (fun _ h lo up => h.1 ⟨lo,up⟩)

def lowOutside (p : Addr) := p.toNat < 2^32 ∧ ¬ Window 0x123fe70 72 p

theorem lowOutside.protected (p : Addr) (hp : UserState.Protected p) : lowOutside p := by
  unfold UserState.Protected BootPT.area Descriptors.Area at hp
  unfold lowOutside Window
  omega

theorem lowOutside.count (s : Fin 16) : Inside lowOutside (countAddr s) 8 := by
  have := count_nat s
  refine ⟨by omega,by omega,?_⟩
  unfold lowOutside Window
  intros
  omega

theorem offHuge.saved (s : Fin 16) (i : Nat) (x : View) :
    Frame (offHuge s i) x.ram (hugeSaved x) := by
  apply (hugeSaved_frame x).mono
  intro p h
  have miss := h.1
  unfold Window at *
  omega

theorem hugeSaved_low (x : View) : Frame lowOutside x.ram (hugeSaved x) := by
  apply (hugeSaved_frame x).mono
  rintro p ⟨_,h⟩
  unfold Window at *
  omega

theorem HugeEffects.present (hi : i < hugePages s) (image : UserState.Image x.ram)
    (back : UserRun.SlotBacked x.ram s) (hit : ¬UserAlloc.emptyAt x.ram s 35 i = true) :
    HugeEffects s i x.ram (hugeSaved x) := by
  have lo := hugeSaved_low x
  refine ⟨image.frame (lo.mono lowOutside.protected),back.frame ?_,offHuge.saved s i x,?_,?_,
    fun h => False.elim (hit h)⟩
  · apply (hugeSaved_frame x).mono
    intro p hp
    have := UserState.slot_high (s := s) hp
    unfold Window
    omega
  · have now := image.frame (lo.mono lowOutside.protected)
    have lim := Nat.lt_of_lt_of_le hi (hugePages_bound s)
    rcases large_leaf (now.slots s) lim with zero | ⟨_,word⟩
    · apply False.elim
      apply hit
      unfold UserAlloc.emptyAt
      rw [← hugeSaved_byte s x lim,low_byte zero]
      rfl
    · unfold hugeBase
      rw [← large_base]
      exact word
  · rw [ite_eq_right hit]
    exact lo.load (lowOutside.count s)

theorem HugeZeroCall.savedStack (a : HugeZeroCall s i x y) (hi : i < hugePages s)
    (b : Direct.HighCopy.HugePost 0x123fe70 s (hugeBase s i) y z) (u : HugeUpdate s i z.ram n) :
    Frame (Window 0x123fe88 56) (hugeSaved x) n := by
  rw [← a.mem]
  refine Frame.trans (b.frame.mono ?_) ((hugeUpdate_frame hi u).mono ?_)
  · intro p hp
    have high := (hugeSlice hi).high.lo
    unfold Direct.HighCopy.offCall
    simp only [BitVec.reduceToNat]
    unfold Window at *
    omega
  · intro p hp
    exact offHugeUpdate.low hi hp.1 (by unfold Window at hp; omega)

theorem HugeZeroCall.effects (a : HugeZeroCall s i x y) (hi : i < hugePages s)
    (image : UserState.Image x.ram) (hole : UserAlloc.emptyAt x.ram s 35 i = true)
    (b : Direct.HighCopy.HugePost 0x123fe70 s (hugeBase s i) y z) (u : HugeUpdate s i z.ram n) :
    HugeEffects s i x.ram n := by
  have high := (hugeSlice hi).high.lo
  have upd := hugeUpdate_frame hi u
  have low : Frame lowOutside x.ram z.ram := by
    refine (hugeSaved_low x).trans ?_
    rw [← a.mem]
    apply b.frame.mono
    intro p hp
    unfold Direct.HighCopy.offCall
    simp only [BitVec.reduceToNat]
    unfold lowOutside Window at *
    omega
  refine ⟨u.image (image.frame (low.mono lowOutside.protected)),b.back.frame ?_,?_,?_,?_,?_⟩
  · apply upd.mono
    intro p hp
    have := UserState.slot_high (s := s) hp
    exact offHugeUpdate.high hi (by omega)
  · refine (offHuge.saved s i x).trans ?_
    rw [← a.mem]
    refine Frame.trans (b.frame.mono ?_) (upd.mono (fun _ h => h.2.2))
    rintro p ⟨stack,frame,_⟩
    refine ⟨frame,?_⟩
    simp only [BitVec.reduceToNat]
    unfold Window at *
    omega
  · rw [flat_cell]
    exact u.word
  · rw [ite_eq_left hole,u.count.read,low.load (n := 64) (lowOutside.count s)]
  · intro _
    have up := (hugeSlice hi).high.hi
    exact b.cleared.frame upd (by omega) (fun _ hp =>
      offHugeUpdate.high hi (Nat.le_trans high hp.1))

end Kernel.Proofs.Direct.SlotModel.UserImage
