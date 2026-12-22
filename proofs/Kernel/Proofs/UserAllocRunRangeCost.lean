import Kernel.Proofs.UserAllocRunMunmapRange

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees SlotMap
open Kernel.Proofs.Direct.UserImage (flat flat_inside)
open Kernel.Proofs.Direct.UserMap (current)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {s : Fin 16} {m n : Ram} {i stop p : Nat} {x : View} {st : Addr}

theorem misses_eq (h : Frame (SlotInit.pages s) m n) (hp : p = 3 ∨ p = 35)
    (hi : i < 16384) : emptyAt n s p i = emptyAt m s p i := by
  have area : Inside (SlotInit.pages s) (flat s p i) 1 := by
    simpa using (flat_inside s hp hi).sub 0 1 (by decide)
  unfold emptyAt
  rw [h.load (n := 8) area]

theorem visit_eq (h : Frame (SlotInit.pages s) m n) (hp : p = 3 ∨ p = 35)
    (hi : i < 16384) (f : Addr → Addr) :
    Frame (SlotInit.pages s) (visitRam m s p i f) (visitRam n s p i f) := by
  rw [visitRam,visitRam,misses_eq h hp hi]
  split
  · exact h
  unfold changeLeaf
  have both := h.storeBoth (cell s (p+i/512) (UserImage.col i)) 0#64
  intro q hq
  have prot : UserState.Protected q := .inl (UserState.pages_area s q hq)
  have left := counter_frame s f (memStore m (cell s (p+i/512) (UserImage.col i)) 0#64) q prot
  have right := counter_frame s f (memStore n (cell s (p+i/512) (UserImage.col i)) 0#64) q prot
  exact (right.trans (both q hq)).trans left.symm

theorem scanCost_eq (head : Nat) (f : Addr → Addr) (hp : p = 3 ∨ p = 35)
    (left : Nat) (hi : i + left ≤ 16384) (h : Frame (SlotInit.pages s) m n) :
    scanCost s head p f left n i = scanCost s head p f left m i := by
  induction left generalizing i m n with
  | zero => rfl
  | succ k ih =>
    have bound : i < 16384 := by omega
    have rest := ih (i := i+1) (by omega) (visit_eq h hp bound f)
    rw [scanCost,scanCost,rest,visitCost,visitCost,misses_eq h hp bound]

def plain4K (s : Fin 16) (i stop : Nat) (m : Ram) :=
  (3 + rangeCost4K s i stop m) + (7 + if current m s then 4 else 3)

def plain2M (s : Fin 16) (i stop : Nat) (m : Ram) :=
  (38 + if i = stop then 0 else 4 + (scanCost s 3 35 remove2M (stop-i) m i + 1)) +
    (2 + if current m s then 2 else 1)

theorem scratch_pages (h : Frame (fun p => ¬ Window 0x123fe18 256 p) m n) (s : Fin 16) :
    Frame (SlotInit.pages s) m n := by
  have tbl := (BootPT.slot_bounds s).1
  apply h.mono
  intro q hq
  unfold SlotInit.pages Window at hq
  unfold Window
  omega

theorem scratch_current (h : Frame (fun p => ¬ Window 0x123fe18 256 p) m n) (s : Fin 16) :
    current n s = current m s := by
  unfold current
  refine congrArg (fun a => a == (bump s.val).setWidth 32) (h.load ?_)
  refine ⟨by decide,by decide,?_⟩
  intro q l u
  simp only [BitVec.reduceToNat] at l u
  unfold Window
  omega

theorem Room.pages (room : Room st) (h : Frame (scratchFree st) m n) (s : Fin 16) :
    Frame (SlotInit.pages s) m n := by
  have tbl := (BootPT.slot_bounds s).1
  have hi := room.hi
  apply h.mono
  intro q hq
  unfold SlotInit.pages Window at hq
  unfold scratchFree Window
  omega

theorem cost4K_eq (room : Room st) (le : i ≤ stop) (hi : stop ≤ 16384)
    (h : Frame (fun p => ¬ Window 0x123fe18 256 p) m x.ram) (s : Fin 16) :
    unmapCost4K s st i stop x = plain4K s i stop m := by
  have frame := (scratch_pages h s).trans (room.pages (room.save4K x) s)
  have eq := scanCost_eq (p := 3) (i := i) 14 remove4K (.inl rfl) (stop-i) (by omega) frame
  unfold unmapCost4K plain4K rangeCost4K
  rw [eq,scratch_current h]

theorem cost2M_eq (room : Room st) (le : i ≤ stop) (hi : stop ≤ 16384)
    (h : Frame (fun p => ¬ Window 0x123fe18 256 p) m x.ram) (s : Fin 16) :
    unmapCost2M s st i stop x = plain2M s i stop m := by
  have frame := (scratch_pages h s).trans (room.pages (room.save2M x) s)
  have eq := scanCost_eq (p := 35) (i := i) 3 remove2M (.inr rfl) (stop-i) (by omega) frame
  unfold unmapCost2M plain2M bodyCost2M
  rw [eq,scratch_current h]

end Kernel.Proofs.Direct.SlotModel.UserAlloc
