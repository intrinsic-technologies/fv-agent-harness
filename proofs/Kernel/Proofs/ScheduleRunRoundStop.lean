import Kernel.Proofs.ScheduleRunRoundEntry

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {x y z : View} {first n d k : Nat} {i v : Fin 16} {ret : Addr}
    {m t : Ram} {idle : Bool}

structure Halted (idle : Bool) (first d : Nat) (ret : Addr) (x : View) : Prop where
  stop : RoundEnd first d (scanBP idle) x
  sp : x.regs[4] = scanTop idle
  stack : ScanWords idle first ret x.ram

structure Tried (idle : Bool) (first n : Nat) (ret : Addr) (x : View) : Prop where
  stop : ∃ d, n ≤ d ∧ (∀ j, n ≤ j → j < d → skipWord x.ram (roundSlot first j)) ∧
    Halted idle first d ret x

theorem Tried.matched (h : Tried idle first n ret y) (mt : Matches y z) :
    Tried idle first n ret z := by
  obtain ⟨d,lo,skip,last⟩ := h.stop
  refine ⟨d,lo,?_,last.stop.matched mt,by rw [mt.regs,last.sp],last.stack.frame mt.mem⟩
  intro j hj hi
  unfold skipWord
  rw [stateWord.frame mt.mem]
  exact skip j hj hi

theorem InScan.stopped (h : InScan idle first n ret x)
    (r : RoundResult first n x y) (fr : Frame Inputs x.ram y.ram) :
    Tried idle first n ret y := by
  obtain ⟨d,lo,skip,last⟩ := r.stop
  rw [h.bp] at last
  exact ⟨d,lo,skip,last,r.sp.trans h.sp,h.stack.frame fr⟩

theorem test_rest (h : InScan idle first n ret x) (le : n ≤ 16) :
    Cert (roundCost first x.ram (16-n) n) x
      (fun y => Tried idle first n ret y ∧ y.ram = x.ram) := by
  apply (round_pass (16-n) (by omega) h.cursor).weaken
  intro y r
  exact ⟨h.stopped r.toRoundResult (by rw [r.ram]; exact Frame.refl _),r.ram⟩

theorem try_round (h : RoundEntry ret x) (seed : scanFirst x.ram = first) :
    Cert (20 + roundCost first x.ram 16 0) x (fun z =>
      Tried false first 0 ret z ∧ Frame OutsideScan x.ram z.ram) := by
  apply Cert.bind (enter_round h)
  rintro y ⟨cursor,fr⟩
  rw [seed] at cursor
  rw [← roundCost.outside fr]
  apply (test_rest cursor (by decide)).weaken
  rintro z ⟨result,mem⟩
  exact ⟨result,by rw [mem]; exact fr⟩

structure RunAt (first n d : Nat) (v : Fin 16) (m : Ram) : Prop where
  lo : n ≤ d
  lt : d < 16
  slot : roundSlot first d = v
  skip : ∀ j, n ≤ j → j < d → skipWord m (roundSlot first j)
  run : stateWord m v = 1

theorem RunAt.frame (r : RunAt first n d v m) (fr : Frame OutsideScan m t) :
    RunAt first n d v t := by
  refine ⟨r.lo,r.lt,r.slot,?_,(stateWord.outside fr v).trans r.run⟩
  intro j hj hi
  unfold skipWord
  rw [stateWord.outside fr]
  exact r.skip j hj hi

theorem RunAt.cost (r : RunAt first n d v m) (left : Nat) (count : n+left = 16) :
    roundCost first m left n = 12*(d-n)+9 := by
  induction left generalizing n with
  | zero =>
    have lo := r.lo
    have lt := r.lt
    omega
  | succ left ih =>
    rw [roundCost]
    by_cases eq : n = d
    · rw [eq,r.slot,r.run,Nat.sub_self]
      rfl
    have lt : n < d := Nat.lt_of_le_of_ne r.lo eq
    have skip := r.skip n (Nat.le_refl _) lt
    have rest : RunAt first (n+1) d v m :=
      ⟨lt,r.lt,r.slot,fun j l u => r.skip j (by omega) u,r.run⟩
    rw [ite_eq_right skip.1,ite_eq_right skip.2,ih rest (by omega)]
    omega

structure AtPop (idle : Bool) (first : Nat) (ret value : Addr) (x : View) : Prop where
  pc : x.pc = 0x20860b
  sp : x.regs[4] = scanTop idle
  picked : x.regs[3] = value
  stack : ScanWords idle first ret x.ram

theorem Tried.picked (h : Tried idle first n ret y) (r : RunAt first n d v y.ram) :
    AtPop idle first ret (slotNum v) y := by
  obtain ⟨j,lo,skip,last⟩ := h.stop
  have le : j ≤ d := by
    apply Classical.byContradiction
    intro gt
    have miss := (skip d r.lo (by omega)).2
    rw [r.slot] at miss
    exact miss r.run
  rcases last.stop with ⟨eq,_⟩ | ⟨lt,hit⟩
  · have := r.lt
    omega
  have eq : j = d := by
    apply Classical.byContradiction
    intro ne
    have s := r.skip j lo (by omega)
    exact hit.elim (fun b => s.1 b.1) (fun a => s.2 a.1)
  rw [eq,r.slot] at hit
  rcases hit with ⟨blocked,_⟩ | ⟨_,pc,bx⟩
  · rw [r.run] at blocked
    contradiction
  exact ⟨pc,last.sp,bx,last.stack⟩

theorem RunAt.self (skip : ∀ u : Fin 16, u ≠ i → skipWord m u)
    (run : stateWord m i = 1) : RunAt (i.val+1) 0 15 i m := by
  refine ⟨by decide,by decide,roundSlot.last i,?_,run⟩
  intro j _ hi
  apply skip
  have diff := roundSlot.distinct hi (by decide) (i.val+1)
  rw [roundSlot.last] at diff
  exact diff

end Kernel.Proofs.Direct.SlotModel.Schedule

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 330000
registry_journal SlotModel.Schedule.try_round
end Kernel.Proofs.Registry.PC.Journal
