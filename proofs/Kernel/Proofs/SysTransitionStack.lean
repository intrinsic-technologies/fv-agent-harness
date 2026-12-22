import Kernel.Proofs.ScheduleRunFrame

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def trapWord (r : Regs) : Nat → Addr
  | 0 => r[15]
  | 1 => r[14]
  | 2 => r[13]
  | 3 => r[12]
  | 4 => r[11]
  | 5 => r[10]
  | 6 => r[9]
  | 7 => r[8]
  | 8 => r[5]
  | 9 => r[7]
  | 10 => r[6]
  | 11 => r[2]
  | 12 => r[1]
  | 13 => r[3]
  | 14 => r[0]
  | 15 => 0x100
  | 16 => 0
  | 17 => r[1]
  | 18 => 0x2b
  | 19 => r[11]
  | 20 => r[4]
  | _ => 0x23

def stackWords (x : View) : Nat → Ram
  | 0 => memStore x.ram 0x62a980 x.regs[4]
  | k+1 => memStore (stackWords x k) (cell stackTF (21-k)) (trapWord x.regs (21-k))

def dispatchStack (x : View) : Ram :=
  memStore (stackWords x 22) 0x123ff48 0x2070b2#64

def OutsideEntry (p : Addr) : Prop :=
  ¬ Window 0x62a980 8 p ∧ ¬ Window 0x123ff48 184 p

theorem stack_cell {j : Nat} (small : j < 22) :
    (cell stackTF j).toNat = 0x123ff50 + 8*j :=
  addr_sum _ _ (by simp [stackTF]; omega)

theorem stack_word (x : View) {k j : Nat} (bound : k ≤ 22) (small : j < 22)
    (pushed : 22 ≤ j + k) :
    WordAt (stackWords x k) (cell stackTF j) (trapWord x.regs j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [stackWords]
    by_cases hit : 21-k = j
    · rw [hit]
      exact WordAt.write _ _ _
    · apply (ih (by omega) (by omega)).past
      unfold Separate
      rw [stack_cell (by omega : 21-k < 22),stack_cell small]
      omega

theorem dispatch_word (x : View) (j : Nat) (small : j < 22) :
    WordAt (dispatchStack x) (cell stackTF j) (trapWord x.regs j) := by
  apply (stack_word x (k := 22) (by decide) small (by omega)).past
  unfold Separate
  rw [stack_cell small]
  simp only [BitVec.reduceToNat]
  omega

theorem stack_frame (x : View) (k : Nat) (bound : k ≤ 22) :
    Frame OutsideEntry x.ram (stackWords x k) := by
  induction k with
  | zero =>
    exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide)
      (fun _ outside lo hi => outside.1 ⟨lo,hi⟩)
  | succ k ih =>
    have addr := stack_cell (by omega : 21-k < 22)
    rw [stackWords]
    refine Frame.afterWrite _ _ _ (ih (by omega)) (by omega) ?_
    intro p outside lo hi
    exact outside.2 (by unfold Window; omega)

theorem dispatch_frame (x : View) : Frame OutsideEntry x.ram (dispatchStack x) := by
  refine Frame.afterWrite _ _ _ (stack_frame x 22 (by decide)) (by decide) ?_
  intro p outside lo hi
  exact outside.2 ⟨lo,Nat.lt_of_lt_of_le hi (by decide)⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
