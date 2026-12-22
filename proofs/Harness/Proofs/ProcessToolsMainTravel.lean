import Harness.Proofs.ProcessToolsMainCollect

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1700000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Attribution Away Call Next User)
open Harness.Spec.Headline Harness.Spec.Runtime
open ToolsShared (CPU)
open _root_.JobChannel.Harness
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n j l m u : Nat} {s t : CPU} {who : Attribution}

structure Quiet (r : KernelRun) (k j l : Nat) : Prop where
  le : j ≤ l
  same : Pipes.taken r k (l-k) .command = Pipes.taken r k (j-k) .command
  miss : ∀ h, j ≤ h → h < l → ¬ Call large r.state 1 h

theorem Quiet.refl : Quiet r k j j :=
  ⟨Nat.le_refl _,rfl,fun _ a b => (Nat.not_lt_of_ge a b).elim⟩

theorem Quiet.edge (next : Next r.state 1 j l)
    (same : Pipes.taken r k (l-k) .command = Pipes.taken r k (j-k) .command)
    (miss : ¬ Call large r.state 1 j) : Quiet r k j l := by
  refine ⟨Nat.le_of_lt next.order,same,?_⟩
  intro h lo hi call
  rcases Nat.eq_or_lt_of_le lo with rfl | lt
  · exact miss call
  exact next.away h lt hi ⟨call.1,call.2.1⟩

theorem Quiet.trans (one : Quiet r k j l) (two : Quiet r k l m) : Quiet r k j m := by
  refine ⟨Nat.le_trans one.le two.le,two.same.trans one.same,?_⟩
  intro h lo hi
  rcases Nat.lt_or_ge h l with lt | ge
  · exact one.miss h lo lt
  exact two.miss h ge hi

theorem Quiet.channels (q : Quiet r k j l) (prior : Channels r k j) : Channels r k l := by
  intro h lo hi call
  rcases Nat.lt_or_ge h j with lt | ge
  · exact prior h lo lt call
  exact (q.miss h ge hi call).elim

theorem travel (kernel : Kernel) (cov : r.Covered (k+n))
    (motion : Follows r k n 1) (owns : CommandIssues r k n who)
    (hi : u ≤ k+n) (target : User r.state u 1)
    (lo : k ≤ j) (le : j ≤ u) (active : Active r j 1 s) (path : Path OffGate s t) :
    (CommandVisit r k u ∧ Quiet r k j u ∧ (u < k+n → ¬ Call large r.state 1 u)) ∨
    ∃ l ≤ u, Quiet r k j l ∧ Active r l 1 t := by
  generalize dist : u-j = fuel
  induction fuel using Nat.strongRecOn generalizing j s with
  | ind d ih =>
    cases path with
    | nil => exact .inr ⟨j,le,.refl,active⟩
    | cons off step tail =>
      rcases Nat.eq_or_lt_of_le le with rfl | lt
      · exact .inl ⟨.inl ⟨_,active,off⟩,.refl,fun bound => (motion _ lo bound _ _ active step).1⟩
      obtain ⟨l,bound,next⟩ := nextTo kernel cov hi active.user lt target
      have later := next.order
      have miss := (motion j lo (Nat.lt_of_lt_of_le lt hi) _ _ active step).1
      obtain ⟨same,v,now,p⟩ := Path.advance motion owns lo (Nat.le_trans bound hi) next active
        step off tail
      have q := Quiet.edge next same miss
      rcases ih (u-l) (by omega) (j := l) (s := v) (by omega) bound now p rfl with
        ⟨visit,endPath,none⟩ | ⟨m,upper,rest,stop⟩
      · exact .inl ⟨visit,q.trans endPath,none⟩
      exact .inr ⟨m,upper,q.trans rest,stop⟩

private theorem exitOnly (h : ExitTrap s) (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (owns : CommandIssues r k n who) (hi : u ≤ k+n) (target : User r.state u 1)
    (lo : k ≤ j) (le : j ≤ u) (active : Active r j 1 s) :
    Quiet r k j u ∧ Active r u 1 s := by
  generalize dist : u-j = fuel
  induction fuel using Nat.strongRecOn generalizing j with
  | ind d ih =>
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact ⟨.refl,active⟩
    obtain ⟨l,bound,next⟩ := nextTo kernel cov hi active.user lt target
    have later := next.order
    rcases h.issue kernel cov pv lo (Nat.lt_of_lt_of_le lt hi) active with
      ⟨miss,stay⟩ | ⟨_,_,last⟩
    · have top := Nat.le_trans bound hi
      have same := taken_same owns active.user next.away (Nat.le_of_lt later) top
        (fun call _ _ => miss call)
      obtain ⟨rest,atExit⟩ := ih (u-l) (by omega) (j := l) (by omega) bound (stay l top next) rfl
      exact ⟨(Quiet.edge next same miss).trans rest,atExit⟩
    exact (last u lt hi target).elim

theorem exitPath (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (motion : Follows r k n 1) (owns : CommandIssues r k n who)
    (hi : u ≤ k+n) (target : User r.state u 1)
    (lo : k ≤ j) (le : j ≤ u) (active : Active r j 1 s)
    (path : Path OffGate s t) (exit : ExitTrap t) :
    CommandVisit r k u ∧ Quiet r k j u ∧
      (u < k+n → Call large r.state 1 u → ParentCall r k u ∧
        ProcessView.nr r.state u = 25 ∧ ¬ ToolIO.FileNumber (r.state u) 1) := by
  rcases travel kernel cov motion owns hi target lo le active path with
    ⟨view,q,miss⟩ | ⟨l,bound,q,last⟩
  · exact ⟨view,q,fun lt call => (miss lt call).elim⟩
  obtain ⟨tail,atExit⟩ := exitOnly exit kernel cov pv owns hi target (Nat.le_trans lo q.le)
    bound last
  refine ⟨.inl ⟨t,atExit,?_⟩,q.trans tail,?_⟩
  · apply below_gate
    rw [exit.site.rip]
    decide
  intro _ _
  have nr := atExit.rax.trans exit.nr
  have number : ProcessView.nr r.state u = 25 := by rw [ProcessView.nr,nr]; rfl
  have clear : ToolIO.NoNetwork (r.state u) 1 := by
    rw [ToolIO.NoNetwork,nr]
    exact ⟨by decide,by decide,fun bad => ((by decide : (25 : BitVec 64) ≠ 30) bad).elim⟩
  refine ⟨.ordinary (by rw [number]; decide) clear,number,?_⟩
  unfold ToolIO.FileNumber
  rw [nr]
  simp

end JobChannel.HTTPS.Agent.ProcessTools.Main
