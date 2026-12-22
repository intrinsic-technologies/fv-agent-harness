import Kernel.Proofs.ScheduleRunRetryResume
import Kernel.Proofs.ScheduleRunRoundStop

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open SlotModel.Schedule (stateWord roundSlot retryIndex RetryAt scanBP scanTop ScanWords
  Tried AtPop)
open SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def NoRunBefore (first n : Nat) (m : Ram) : Prop :=
  ∀ j < n, stateWord m (roundSlot first j) ≠ 1

structure WaitingRetry (idle : Bool) (first d : Nat) (ret : Addr) (x : View) : Prop where
  lt : d < 16
  before : NoRunBefore first d x.ram
  blocked : stateWord x.ram (roundSlot first d) = 2
  cursor : RetryAt first d (scanBP idle) x
  sp : x.regs[4] = scanTop idle
  stack : ScanWords idle first ret x.ram

def WaitingEnd (idle : Bool) (first : Nat) (ret : Addr) (x : View) : Prop :=
  ((∀ v, stateWord x.ram v ≠ 1) ∧ x.pc = 0x208606 ∧ x.regs[4] = scanTop idle ∧
    ScanWords idle first ret x.ram) ∨
  ∃ v, stateWord x.ram v = 1 ∧ AtPop idle first ret (slotNum v) x

variable {x : View} {m : Ram} {first n : Nat} {ret : Addr} {idle : Bool}

theorem NoRunBefore.full (h : NoRunBefore first 16 m) (v : Fin 16) :
    stateWord m v ≠ 1 := by
  let j := (v.val + 16 - first % 16) % 16
  have eq : roundSlot first j = v := by
    apply Fin.ext
    change (first + (v.val + 16 - first % 16) % 16) % 16 = v.val
    omega
  rw [← eq]
  exact h j (Nat.mod_lt _ (by decide))

theorem NoRunBefore.rechecked (h : NoRunBefore first n m) :
    NoRunBefore first (retryIndex first n m) m := by
  unfold retryIndex
  split
  · exact h
  rename_i miss
  intro j lt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with prev | rfl
  · exact h j prev
  exact miss

theorem waitingEnd (h : Tried idle first n ret x) (prev : NoRunBefore first n x.ram) :
    (∃ d, n ≤ d ∧ WaitingRetry idle first d ret x) ∨ WaitingEnd idle first ret x := by
  obtain ⟨d,lo,skip,halt⟩ := h.stop
  have earlier : NoRunBefore first d x.ram := by
    intro j lt
    rcases Nat.lt_or_ge j n with old | fresh
    · exact prev j old
    exact (skip j fresh lt).2
  rcases halt.stop with ⟨last,pc⟩ | ⟨lt,⟨wait,atRetry⟩ | ⟨run,pc,bx⟩⟩
  · subst d
    exact .inr (.inl ⟨earlier.full,pc,halt.sp,halt.stack⟩)
  · exact .inl ⟨d,lo,lt,earlier,wait,atRetry,halt.sp,halt.stack⟩
  exact .inr (.inr ⟨roundSlot first d,run,pc,halt.sp,bx,halt.stack⟩)

theorem waitingRetryEnd (h : Tried idle first (retryIndex first n x.ram) ret x)
    (prev : NoRunBefore first n x.ram) :
    (∃ d, n < d ∧ WaitingRetry idle first d ret x) ∨ WaitingEnd idle first ret x := by
  rcases waitingEnd h prev.rechecked with ⟨d,lo,hit⟩ | done
  · refine .inl ⟨d,?_,hit⟩
    unfold retryIndex at lo
    split at lo
    · rename_i run
      apply Nat.lt_of_le_of_ne lo
      intro eq
      subst d
      exact absurd (run.symm.trans hit.blocked) (by decide)
    exact lo
  exact .inr done

end Kernel.Proofs.Direct.RunGuardCold
