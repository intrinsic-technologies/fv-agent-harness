import Harness.Proofs.ProcessCoreState
import Harness.Proofs.ProcessCoreResult

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessCore
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Execution Harness.Spec.Runtime
open Core (CPU)
variable {r : KernelRun} {k n i j l : Nat} {s t u : CPU} {known next : Nat → Bool}

def Silent (r : KernelRun) (k i j : Nat) : Prop :=
  i ≤ j ∧ ∀ a, i ≤ a → a < j → ¬ Call large r.state 2 (k+a)

theorem Silent.trans (h : Silent r k i j) (g : Silent r k j l) : Silent r k i l := by
  refine ⟨Nat.le_trans h.1 g.1,?_⟩
  intro a lo hi
  rcases Nat.lt_or_ge a j with lt | le
  · exact h.2 _ lo lt
  · exact g.2 _ le hi

theorem Silent.unobserved (h : Silent r k i j) (trace : Scheduled r k n)
    (start : i = 0 ∨ User r.state (k+i) 2) (hi : j ≤ n) :
    Core.Unobserved (Pipes.processTape r k) i j := by
  obtain ⟨_,hist,_⟩ := trace.view.pipes
  exact quiet trace.kernel trace.covered (trace.view.checked trace.kernel trace.first)
    hist start h.1 hi h.2

def ReadsWrites (r : KernelRun) (k i : Nat) : Prop :=
  ∀ a, k ≤ a → a < k+i → Call large r.state 2 a → nr r.state a = 0 ∨ nr r.state a = 1

theorem ReadsWrites.silent (h : ReadsWrites r k i) (g : Silent r k i j) : ReadsWrites r k j := by
  intro a lo hi call
  by_cases prev : a < k+i
  · exact h _ lo prev call
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact (g.2 a (by omega) (by omega) call).elim

theorem ReadsWrites.advance (h : ReadsWrites r k i) (visit : ProcessView.Next r.state 2 (k+i) (k+j))
    (op : nr r.state (k+i) = 0 ∨ nr r.state (k+i) = 1) : ReadsWrites r k j := by
  intro a lo hi call
  rcases Nat.lt_trichotomy a (k+i) with lt | eq | gt
  · exact h _ lo lt call
  · exact eq.symm ▸ op
  · exact (visit.away a gt hi ⟨call.1,call.2.1⟩).elim

structure Boundary (r : KernelRun) (k n i : Nat) (known : Nat → Bool) (s : CPU) : Prop where
  hi : i ≤ n
  user : User r.state (k+i) 2
  before : ReadsWrites r k i
  matched : Aligned known (r.state (k+i)) s

theorem Boundary.interrupt (h : Boundary r k n i known s) (trace : Scheduled r k n)
    (lt : i < n) (hit : NmiDeliveredAt r.env r.signals r.initial (k+i))
    (priv : (r.state (k+i+1)).cpu.CPL = 0) :
    Silent r k i n ∨ ∃ j, k+j = k+i+2 ∧ ProcessView.Next r.state 2 (k+i) (k+j) ∧
      Silent r k i j ∧ Boundary r k n j known s := by
  have no : ¬ Call large r.state 2 (k+i) :=
    fun c => no_nmi_on_call trace.kernel (trace.covered.mono (by omega)) c hit
  have gap {l : Nat} (hi : i ≤ l) (away : Away r.state 2 (k+i) (k+l)) :
      Silent r k i l := by
    refine ⟨hi,?_⟩
    intro a lo last call
    rcases Nat.eq_or_lt_of_le lo with eq | later
    · exact no (by rwa [eq])
    · exact away (k+a) (by omega) (by omega) ⟨call.1,call.2.1⟩
  rcases next_visit trace.kernel trace.covered h.user with away | ⟨j,bound,after,visit⟩
  · exact .inl (gap h.hi fun a lo hi => away a lo (by omega))
  have idle := gap (Nat.le_of_lt after) visit.away
  rcases trace.view.interrupt (k+i) (k+j) (by omega) (by omega) visit no with
      adj | ⟨_,later,same,_,stable⟩ | ⟨call,_⟩
  · have cpl := visit.stop.1
    rw [adj,priv] at cpl
    contradiction
  · exact .inr ⟨j,later,visit,idle,bound,visit.stop,h.before.silent idle,h.matched.nmi same stable⟩
  · exact (no call).elim

def Interrupted (r : KernelRun) (k i : Nat) :=
  NmiDeliveredAt r.env r.signals r.initial (k+i) ∧ (r.state (k+i+1)).cpu.CPL = 0

theorem Boundary.skip {P : Nat → Prop} (h : Boundary r k n i known s) (trace : Scheduled r k n)
    (init : P i) (carry : ∀ a b, b ≤ n → k+b = k+a+2 →
      ProcessView.Next r.state 2 (k+a) (k+b) → ¬ Call large r.state 2 (k+a) → P a → P b) :
    Silent r k i n ∨ ∃ j, Silent r k i j ∧ Boundary r k n j known s ∧ j < n ∧
      ¬ Interrupted r k j ∧ P j := by
  have le := h.hi
  suffices ∀ fuel, n - i ≤ fuel → Silent r k i n ∨
      ∃ j, Silent r k i j ∧ Boundary r k n j known s ∧ j < n ∧ ¬ Interrupted r k j ∧ P j from
    this (n-i) (Nat.le_refl _)
  intro fuel
  induction fuel generalizing i with
  | zero =>
    intro hi
    exact .inl ⟨le,fun a l r => False.elim (by omega)⟩
  | succ fuel ih =>
    intro hi
    rcases Nat.eq_or_lt_of_le le with eq | lt
    · exact .inl ⟨le,fun a l r => False.elim (by omega)⟩
    by_cases pending : Interrupted r k i
    · rcases h.interrupt trace lt pending.1 pending.2 with done | ⟨j,later,visit,idle,z⟩
      · exact .inl done
      have atJ := carry i j z.hi later visit (idle.2 i (Nat.le_refl _) (by omega)) init
      rcases ih z atJ z.hi (by omega) with last | ⟨l,wait,ready,more,go,kept⟩
      · exact .inl (idle.trans last)
      · exact .inr ⟨l,idle.trans wait,ready,more,go,kept⟩
    · exact .inr ⟨i,⟨Nat.le_refl _,fun a l r => False.elim (by omega)⟩,h,lt,pending,init⟩

theorem Boundary.first (hi : i ≤ n) (first : FirstVisit r.state 2 (k+i))
    (init : Aligned known (r.state (k+i)) s) :
    Silent r k 0 i ∧ Boundary r k n i known s := by
  have idle : Silent r k 0 i := by
    refine ⟨Nat.zero_le _,?_⟩
    intro a _ lt call
    exact first.2 (k+a) (by omega) ⟨call.1,call.2.1⟩
  have fresh : ReadsWrites r k 0 := fun a lo lt => False.elim (by omega)
  exact ⟨idle,hi,first.1,fresh.silent idle,init⟩

end JobChannel.HTTPS.Agent.ProcessCore
