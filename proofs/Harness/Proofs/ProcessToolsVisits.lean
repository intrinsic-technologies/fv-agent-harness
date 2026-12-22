import Harness.Proofs.ProcessToolsView
import Harness.Proofs.ProcessToolsRead
import Harness.Proofs.ProcessCoreEvents

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessTools
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Execution
variable {r : KernelRun} {k n j l : Nat} {p : Slot} {who : Attribution}

theorem tools_pid (kernel : Kernel) (cov : r.Covered j) (user : User r.state j 1) :
    pid r.state j 1 = 2 := by
  have policy := ((((kernel.confinement.transport r.signals).2 _ _ _ r.boot).2.2 j cov).2.2.2.2.2.1 user.1)
  obtain ⟨slot,active,live,_⟩ := policy.1
  obtain rfl : slot = 1 := Option.some.inj (active.symm.trans user.2)
  obtain ⟨_,_,lo,_,orig⟩ := (policy.2.2.2 1 (.inl live)).1 (by decide)
  exact (orig j lo (Nat.le_refl _)).2.1

theorem command_issues (kernel : Kernel) (cov : r.Covered (k+n))
    (hist : PipeHistory who large r.state k (k+n)) : CommandIssues r k n who := by
  intro u lt xs cm
  exact ProcessCore.commit_issuer (d := .command) (wr := false) kernel cov hist lt cm

private theorem previous (P : Nat → Prop) (l : Nat) :
    (∀ j < l, ¬ P j) ∨ ∃ j < l, P j ∧ ∀ t, j < t → t < l → ¬ P t := by
  induction l with
  | zero => exact .inl (fun j h => (Nat.not_lt_zero _ h).elim)
  | succ l ih =>
    by_cases now : P l
    · exact .inr ⟨l,Nat.lt_succ_self _,now,fun t lo hi => by omega⟩
    rcases ih with none | ⟨j,lt,hj,gap⟩
    · left
      intro t hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
      · exact now
      · exact none t lt
    · right
      refine ⟨j,by omega,hj,?_⟩
      intro t lo hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
      · exact now
      · exact gap t lo lt

theorem visit_induction (kernel : Kernel) (cov : r.Covered (k+n))
    (first : FirstUser r.state k) (P : Nat → Prop)
    (initial : ∀ j, k ≤ j → j ≤ k+n → FirstVisit r.state 1 j → P j)
    (advance : ∀ j l, k ≤ j → l ≤ k+n → Next r.state 1 j l → P j → P l) :
    ∀ l, k ≤ l → l ≤ k+n → User r.state l 1 → P l := by
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro lo hi visitor
    rcases previous (fun j => User r.state j 1) l with none | ⟨j,lt,start,gap⟩
    · exact initial l lo hi ⟨visitor,none⟩
    have low : k ≤ j := Nat.le_of_not_gt (fun h => first.2 j h start.1)
    have high := Nat.le_trans (Nat.le_of_lt lt) hi
    have same := (tools_pid kernel (cov.mono hi) visitor).trans
      (tools_pid kernel (cov.mono high) start).symm
    exact advance j l low hi ⟨start,lt,gap,visitor,same⟩ (ih j lt low high start)

theorem no_call_nmi (kernel : Kernel) (cov : r.Covered (j+1))
    (del : NmiDeliveredAt r.env r.signals r.initial j) : ¬ Call large r.state p j := by
  intro call
  have ret := nmiReturns_at_two rfl kernel.ingress.robustness.interrupts.nmiReturns r.boot cov del
  have ip : (r.state (j+1)).cpu.RIP = Kernel.Spec.KernelLinkMap.pinned.nmiIretqPc :=
    ret.2.2.2.2.2.2.1
  exact (by decide : Kernel.Spec.KernelLinkMap.pinned.nmiIretqPc ≠ large.lstarRip)
    (ip.symm.trans call.2.2.2.1)

theorem next_call (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (lo : k ≤ j) (hi : l ≤ k+n) (next : Next r.state p j l)
    (call : Call large r.state p j) : ReplayResult r p j l := by
  rcases pv.resume p j l lo hi next with h | ⟨del,_⟩ | ⟨_,ret⟩
  · subst l
    have bad := next.stop.1.symm.trans call.2.2.1
    contradiction
  · exact False.elim (no_call_nmi kernel (cov.mono (Nat.le_trans next.order hi)) del call)
  · exact ret

end JobChannel.HTTPS.Agent.ProcessTools
