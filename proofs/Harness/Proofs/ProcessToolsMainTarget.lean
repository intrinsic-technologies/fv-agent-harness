import Harness.Proofs.ProcessToolsMainClassify
import Harness.Proofs.ProcessToolsMainRows
import Harness.Proofs.ProcessToolsCommandCuts

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Attribution Away Call FirstVisit Next User)
open Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessWorkspace (Entries Rejected Startup)
open Harness.Proofs.ProcessWorkRun (ChildCalls)

variable {r : KernelRun} {k n j l u : Nat} {P : RunCondition} {who : Attribution}

def Earlier (r : KernelRun) (k n : Nat) : Prop :=
  ∀ i f a, (ToolIO.frames r k n)[i]? = some f → Tools.prepare f = some a →
    i+1 < (ToolIO.frames r k n).length → Entered r k n i f a

structure FinalCut (r : KernelRun) (k n : Nat) : Prop where
  setup : ChildCalls r k n → Startup r k n
  earlier : Earlier r k n

structure Target (P : RunCondition) (r : KernelRun) (k n u : Nat) : Prop where
  visit : CommandVisit r k u
  issue : u < k+n → Call large r.state 1 u → Observed P r k n u
  finish : u < k+n → Away r.state 1 u (k+n) → FinalCut r k n

def Replay (P : RunCondition) (r : KernelRun) (k n : Nat) : Prop :=
  ∀ u, k ≤ u → u ≤ k+n → User r.state u 1 → Target P r k n u

private theorem least {Q : Nat → Prop} (hit : Q u) :
    ∃ t ≤ u, Q t ∧ ∀ h < t, ¬ Q h := by
  induction u using Nat.strongRecOn with
  | ind t ih =>
    by_cases prev : ∃ h < t, Q h
    · obtain ⟨h,lt,q⟩ := prev
      obtain ⟨l,le,ql,none⟩ := ih h lt q
      exact ⟨l,by omega,ql,none⟩
    exact ⟨t,Nat.le_refl _,hit,fun h lt q => prev ⟨h,lt,q⟩⟩

theorem nextTo (kernel : Kernel) (cov : r.Covered (k+n)) (hi : u ≤ k+n)
    (start : User r.state j 1) (lt : j < u) (target : User r.state u 1) :
    ∃ l ≤ u, Next r.state 1 j l := by
  obtain ⟨l,le,⟨later,stop⟩,none⟩ :=
    least (Q := fun t => j < t ∧ User r.state t 1) (u := u) ⟨lt,target⟩
  exact ⟨l,le,start,later,fun h a b user => none h b ⟨a,user⟩,stop,
    (tools_pid kernel (cov.mono (Nat.le_trans le hi)) stop).trans
      (tools_pid kernel (cov.mono (by omega)) start).symm⟩

theorem replayOfFirst (first : FirstUser r.state k)
    (walk : ∀ j u, k ≤ j → j ≤ u → u ≤ k+n → FirstVisit r.state 1 j →
      User r.state u 1 → Target P r k n u) : Replay P r k n := by
  intro u _ hi user
  obtain ⟨j,le,seen,none⟩ := least (Q := fun h => User r.state h 1) user
  have lo : k ≤ j := Nat.le_of_not_gt (fun lt => first.2 j lt seen.1)
  exact walk j u lo le hi ⟨seen,none⟩ user

private theorem lastBefore (stop : Nat) (Q : Nat → Prop) :
    (∀ j < stop, ¬ Q j) ∨ ∃ j < stop, Q j ∧ ∀ l, j < l → l < stop → ¬ Q l := by
  induction stop with
  | zero => exact .inl (fun j lt => (Nat.not_lt_zero j lt).elim)
  | succ stop ih =>
    by_cases hit : Q stop
    · exact .inr ⟨stop,Nat.lt_succ_self _,hit,fun h a b => by omega⟩
    rcases ih with none | ⟨j,lt,start,gap⟩
    · refine .inl ?_
      intro h bound
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ bound) with rfl | lt
      · exact hit
      · exact none h lt
    refine .inr ⟨j,Nat.lt_succ_of_lt lt,start,?_⟩
    intro h a bound
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ bound) with rfl | lt
    · exact hit
    · exact gap h a lt

theorem emptyBefore (owns : CommandIssues r k n who)
    (none : ∀ h, k ≤ h → h < k+n → ¬ Call large r.state 1 h) :
    Pipes.taken r k n .command = [] := by
  suffices all : ∀ m ≤ n, Pipes.taken r k m .command = [] from all n (Nat.le_refl _)
  intro m
  induction m with
  | zero => exact fun _ => rfl
  | succ m ih =>
    intro le
    have nil : Pipes.read r k m .command = [] := by
      apply Classical.byContradiction
      intro nonempty
      have cm : ProcessView.Commit r.state k (k+m) (Pipes.index .command) false
          (Pipes.read r k m .command) := by
        refine ⟨by omega,?_⟩
        rw [Nat.add_sub_cancel_left]
        exact Pipes.read_transfer.mpr ⟨nonempty,rfl⟩
      obtain ⟨h,_,lt,src⟩ := owns m le _ cm
      exact none (k+h) (by omega) (by omega) src.call
    rw [Pipes.taken_next,nil,List.append_nil,ih (by omega)]

theorem Earlier.empty (none : Pipes.taken r k n .command = []) : Earlier r k n := by
  have nil : ToolIO.frames r k n = [] := by unfold ToolIO.frames; rw [none]; rfl
  intro i f a hit _ _
  rw [nil,List.getElem?_nil] at hit
  contradiction

theorem FinalCut.empty (owns : CommandIssues r k n who)
    (none : ∀ h, k ≤ h → h < k+n → ¬ Call large r.state 1 h) : FinalCut r k n := by
  have zero := emptyBefore owns none
  have nil : ToolIO.frames r k n = [] := by unfold ToolIO.frames; rw [zero]; rfl
  refine ⟨?_,Earlier.empty zero⟩
  intro children
  have eq := (SetupRows.empty none).all children
  refine ⟨fun _ => {},?_,fun ne => (ne nil).elim⟩
  rw [eq]
  exact .nil (fun ne => (ne nil).elim)

theorem Replay.last (all : Replay P r k n) (first : FirstUser r.state k)
    (owns : CommandIssues r k n who) : FinalCut r k n := by
  rcases lastBefore (k+n) (fun h => User r.state h 1) with none | ⟨j,hi,visit,gap⟩
  · exact FinalCut.empty owns (fun h _ lt call => none h lt ⟨call.1,call.2.1⟩)
  have lo := Nat.le_of_not_gt (show ¬ j < k from fun lt => first.2 j lt visit.1)
  exact (all j lo (Nat.le_of_lt hi) visit).finish hi gap

theorem Replay.plan (all : Replay P r k n) : ∃ Q : Nat → Prop, VisitPlan r k n Q := by
  refine ⟨CommandVisit r k,?_,?_,fun _ _ _ _ view => view⟩
  · exact fun j lo hi vis => (all j lo hi vis.1).visit
  · exact fun j l lo hi next _ =>
      (all l (Nat.le_trans lo (Nat.le_of_lt next.order)) hi next.stop).visit

theorem Replay.history (all : Replay P r k n) : ParentHistory P r k n := by
  intro h lo hi call
  exact (all h lo (Nat.le_of_lt hi) ⟨call.1,call.2.1⟩).issue hi call

theorem Replay.workspace (all : Replay P r k n) (first : FirstUser r.state k)
    (owns : CommandIssues r k n who) (children : ChildCalls r k n) :
    Startup r k n ∧ Rejected r k n ∧ Entries r k n := by
  have cut := all.last first owns
  exact ⟨cut.setup children,all.history.rejected children,all.history.entries cut.earlier⟩

end JobChannel.HTTPS.Agent.ProcessTools.Main
