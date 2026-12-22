import Kernel.Proofs.SysTransitionCopyOutEntry
import Kernel.Proofs.RunGuardEarlyTx

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open Assembly Assembly.Slice
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

namespace NetRun
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {k : Nat}

def EarlySafe (e : PlatformEnv) (b : PlatformState) : Prop :=
  ∀ {alt : SignalSchedule} {cut i : Nat}, Resume.Ceases alt cut →
    Kernel.Proofs.Checked.FirstUser (traceWith e alt b) i → ∀ t < i,
    SlotModel.SysTransition.RxSafe (traceWith e alt b t) ∧
    Frame BudgetBytes (traceWith e alt b t).cpu.external (traceWith e alt b (t+1)).cpu.external

theorem boot_tickSafe {o : StepObs} (hb : Booted pin w e b)
    (pre : EgressRun.BeforeTx e sig b k c)
    (budget : Frame BudgetBytes b.cpu.external c.cpu.external)
    (past : Console.PreUser (traceWith e sig b) k)
    (kernel : c.cpu.CPL = 0) (safe : SlotModel.SysTransition.RxSafe c)
    (step : Edge e sig k c d o) (quiet : EgressRun.QuietTx k c d o)
    (kept : Frame BudgetBytes c.cpu.external d.cpu.external) : Obligation w e sig b k := by
  have now : (traceWith e sig b k).cpu.CPL ≠ 3 := by
    rw [pre.state,kernel]
    decide
  have none : ¬ ∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3 := by
    rintro ⟨i,le,user⟩
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · exact past i lt user
    · exact now user
  have bounds := budget_initial (c := c) hb budget
  have counts := budget_eq (c := c) (d := d) kept
  obtain ⟨_,atNext,obs⟩ := step.actual pre.state pre.cover
  refine ⟨fun first => (now first.1).elim,?_,?_,idle_emissions pre.emissions,?_,
    fun user => (now user).elim,fun has => (none has).elim,fun _ => ?_⟩
  · rw [pre.state]; exact bounds.1
  · rw [pre.state]; exact bounds.2
  · apply SlotModel.SysTransition.receiveCopy_of_safe
    rw [pre.state]
    exact safe
  · refine ⟨?_,?_,pre.authority hb step quiet _,?_,?_,fun user => (now user).elim,
      fun has => (none has).elim⟩
    · rw [pre.state,atNext]; exact Nat.le_of_eq counts.1.symm
    · rw [pre.state,atNext]; exact Nat.le_of_eq counts.2.symm
    · intro _ hit
      have empty : Tx.txDoorbellWrites (obsWith e sig b k) = [] := by rw [obs]; exact quiet
      rw [empty] at hit
      contradiction
    · intro _ enter
      exact (now enter.1).elim

theorem earlyOfSafe {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} (hb : Booted pin w e b)
    (protect : EarlySafe e b)
    (n : Nat) (path : Span e sig (Assembly.Tick w e sig b) 0 b (n+1)
      (traceWith e sig b (n+1))) : Obligation w e sig b n := by
  have steps := ((path.map (Q := fun t a c o =>
    Edge e sig t a c o ∧ a.cpu.CPL = 0) fun _ _ _ _ edge hit =>
      ⟨edge,hit.kernel⟩).traced (b₀ := b) rfl covered_zero).2.2
  have past : Console.PreUser (traceWith e sig b) (n+1) := by
    intro t lt
    rw [(steps t (Nat.zero_le _) lt).2]
    decide
  obtain ⟨alt,i,same,stop,bound,first⟩ := firstBeyond hb past
  have safe : ∀ t < n+1, SlotModel.SysTransition.RxSafe (traceWith e sig b t) ∧
      Frame BudgetBytes (traceWith e sig b t).cpu.external (traceWith e sig b (t+1)).cpu.external := by
    intro t lt
    rw [same.state (Nat.le_of_lt lt),same.state lt]
    exact protect stop first t (Nat.lt_of_lt_of_le lt bound)
  have budget : ∀ j ≤ n, Frame BudgetBytes b.cpu.external (traceWith e sig b j).cpu.external := by
    intro j le
    induction j with
    | zero => exact Frame.refl _
    | succ j ih =>
      exact (ih (Nat.le_of_succ_le le)).trans (safe j (Nat.lt_succ_of_lt le)).2
  obtain ⟨edge,kernel⟩ := steps n (Nat.zero_le _) (Nat.lt_succ_self _)
  obtain ⟨pc,kept⟩ := safe n (Nat.lt_succ_self _)
  exact boot_tickSafe hb (beforeUserTx hb path n (Nat.le_succ _)) (budget n (Nat.le_refl _))
    (fun t lt => past t (Nat.lt_succ_of_lt lt)) kernel pc edge
    (quietBeforeUser hb past (Nat.lt_succ_self _)) kept

end NetRun

end Kernel.Proofs.Direct
