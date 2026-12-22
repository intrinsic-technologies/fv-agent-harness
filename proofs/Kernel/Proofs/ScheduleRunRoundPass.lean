import Kernel.Proofs.ScheduleRunRound
import Kernel.Proofs.ScheduleRunJournalSites

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {first n : Nat} {x y z : View} {v : Fin 16} {m : Ram}

def stateWord (m : Ram) (v : Fin 16) := memLoad m (fieldAddr v 688) 32

def skipWord (m : Ram) (v : Fin 16) : Prop := stateWord m v ≠ 2 ∧ stateWord m v ≠ 1

structure Probed (v : Fin 16) (x y : View) : Prop where
  pc : y.pc = if stateWord x.ram v = 2 then 0x208554 else 0x2085f0
  state : y.regs[2] = fieldAddr v 688
  idx : y.regs[13] = slotNum v
  off : y.regs[14] = stride v
  keep : KeepsRegs [2,13,14] x.regs y.regs
  ram : y.ram = x.ram

theorem probe_slot (pc : x.pc = 0x208530) (idx : scanIndex x = slotNum v) :
    Cert 6 x (Probed v x) := by
  apply Cert.bind (m := 2) (scan_candidate pc idx)
  intro a ha
  apply (scan_blocked ha.pc ha.off).weaken
  rintro b ⟨ip,regs,mem⟩
  refine ⟨?_,by rw [regs,ha.state],by rw [regs,ha.idx],by rw [regs,ha.off],?_,mem.trans ha.ram⟩
  · rw [ip,ha.ram]
    by_cases h : stateWord x.ram v = 2
    · rw [ite_eq_left h]
      unfold stateWord at h
      rw [h]
      rfl
    rw [ite_eq_right h]
    unfold stateWord at h
    rw [beq_eq_false_iff_ne.mpr h]
    rfl
  rw [regs]
  exact ha.keep

theorem skip_slot (h : RoundCursor first n x) (lt : n < 16)
    (miss : skipWord x.ram (roundSlot first n)) : Cert 12 x (Advanced first n x) := by
  apply Cert.bind (m := 6) (probe_slot (h.at_test lt) h.index)
  intro a p
  have ip := p.pc.trans (ite_eq_right miss.1)
  have base := (p.keep 6 (by decide) (by decide)).trans h.base
  have count := (p.keep 12 (by decide) (by decide)).trans h.count
  apply (scan_advance lt ip base count p.state (by rw [p.ram]; exact miss.2)).weaken
  intro b next
  exact ⟨next.cursor,next.sp.trans (p.keep 4 (by decide) (by decide)),
    next.bp.trans (p.keep 5 (by decide) (by decide)),next.ram.trans p.ram⟩

structure RetryAt (first n : Nat) (bp : Addr) (y : View) : Prop where
  pc : y.pc = 0x208554
  bpAt : y.regs[5] = bp
  base : y.regs[6] = bump first
  count : y.regs[12] = bump n
  state : y.regs[2] = fieldAddr (roundSlot first n) 688
  idx : y.regs[13] = slotNum (roundSlot first n)
  off : y.regs[14] = stride (roundSlot first n)

def RoundEnd (first k : Nat) (bp : Addr) (y : View) : Prop :=
  (k = 16 ∧ y.pc = 0x208606) ∨
  k < 16 ∧ ((stateWord y.ram (roundSlot first k) = 2 ∧ RetryAt first k bp y) ∨
    (stateWord y.ram (roundSlot first k) = 1 ∧ y.pc = 0x20860b ∧
      y.regs[3] = slotNum (roundSlot first k)))

structure RoundResult (first n : Nat) (x y : View) : Prop where
  sp : y.regs[4] = x.regs[4]
  stop : ∃ k, n ≤ k ∧ (∀ d, n ≤ d → d < k → skipWord y.ram (roundSlot first d)) ∧
    RoundEnd first k x.regs[5] y

structure RoundPass (first n : Nat) (x y : View) : Prop extends RoundResult first n x y where
  ram : y.ram = x.ram

theorem RoundPass.before (miss : skipWord x.ram (roundSlot first n))
    (s : Advanced first n x y) (tail : RoundPass first (n+1) y z) : RoundPass first n x z := by
  obtain ⟨k,lo,previous,last⟩ := tail.stop
  rw [s.bp] at last
  refine ⟨⟨tail.sp.trans s.sp,k,by omega,?_,last⟩,tail.ram.trans s.ram⟩
  intro d hd hi
  by_cases eq : d = n
  · rw [eq,tail.ram,s.ram]
    exact miss
  exact previous d (by omega) hi

def roundCost (first : Nat) (m : Ram) : Nat → Nat → Nat
  | 0, _ => 0
  | left+1, n =>
    if stateWord m (roundSlot first n) = 2 then 6
    else if stateWord m (roundSlot first n) = 1 then 9
    else 12 + roundCost first m left (n+1)

theorem round_pass (left : Nat) (count : n + left = 16) (h : RoundCursor first n x) :
    Cert (roundCost first x.ram left n) x (RoundPass first n x) := by
  induction left generalizing n x with
  | zero =>
    have eq : n = 16 := by omega
    have pc : x.pc = 0x208606 := by rw [h.pc,eq]; rfl
    exact .done ⟨⟨rfl,n,Nat.le_refl _,fun d lo hi => by omega,.inl ⟨eq,pc⟩⟩,rfl⟩
  | succ left ih =>
    have lt : n < 16 := by omega
    rw [roundCost]
    by_cases blocked : stateWord x.ram (roundSlot first n) = 2
    · rw [ite_eq_left blocked]
      apply (probe_slot (h.at_test lt) h.index).weaken
      intro y p
      have bp := p.keep 5 (by decide) (by decide)
      have retry : RetryAt first n x.regs[5] y :=
        ⟨p.pc.trans (ite_eq_left blocked),bp,(p.keep 6 (by decide) (by decide)).trans h.base,
          (p.keep 12 (by decide) (by decide)).trans h.count,p.state,p.idx,p.off⟩
      exact ⟨⟨p.keep 4 (by decide) (by decide),n,Nat.le_refl _,fun d lo hi => by omega,
        .inr ⟨lt,.inl ⟨by rw [p.ram]; exact blocked,retry⟩⟩⟩,p.ram⟩
    rw [ite_eq_right blocked]
    by_cases run : stateWord x.ram (roundSlot first n) = 1
    · rw [ite_eq_left run]
      apply (found_runnable (h.at_test lt) h.index run).weaken
      intro y found
      exact ⟨⟨found.sp,n,Nat.le_refl _,fun d lo hi => by omega,
        .inr ⟨lt,.inr ⟨by rw [found.ram]; exact run,found.pc,found.picked⟩⟩⟩,found.ram⟩
    rw [ite_eq_right run]
    have skip : skipWord x.ram (roundSlot first n) := ⟨blocked,run⟩
    apply Cert.bind (skip_slot h lt skip)
    intro y step
    rw [← step.ram]
    exact (ih (n := n+1) (by omega) step.cursor).weaken fun _ tail => tail.before skip step

end Kernel.Proofs.Direct.SlotModel.Schedule

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
registry_journal SlotModel.Schedule.round_pass
end Kernel.Proofs.Registry.PC.Journal
