import Harness.Proofs.ProcessTransportCursorCall

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Proofs.Direct.ProcessSwitch (ServiceCallResume)
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Execution
open Kernel.Spec.Statement Kernel.Spec
open _root_.Harness.Spec.Runtime (large)

variable {r : KernelRun} {j k t l : Nat}

theorem servicePid (kernel : JobChannel.HTTPS.Agent.Kernel)
    (cov : r.Covered j) (user : User r.state j 0) : pid r.state j 0 = 1 := by
  have policy := ((((kernel.confinement.transport r.signals).2 _ _ _ r.boot).2.2 j cov).2.2.2.2.2.1 user.1)
  obtain ⟨slot,active,live,_⟩ := policy.1
  obtain rfl : slot = 0 := Option.some.inj (active.symm.trans user.2)
  obtain ⟨_,_,lo,_,orig⟩ := (policy.2.2.2 0 (.inl live)).1 (by decide)
  exact (orig j lo (Nat.le_refl _)).2.1

theorem Horizon.next (p : Horizon r k t) (start : User r.state j 0) :
    Away r.state 0 j t ∨ ∃ l, l ≤ t ∧ Next r.state 0 j l := by
  by_cases gap : Away r.state 0 j t
  · exact .inl gap
  have someLater : ∃ l, j < l ∧ l < t ∧ User r.state l 0 := by
    apply Classical.byContradiction
    intro no
    exact gap fun l lo hi visit => no ⟨l,lo,hi,visit⟩
  obtain ⟨l,lo,hi,stop⟩ := someLater
  right
  induction l using Nat.strongRecOn with
  | ind l ih =>
    by_cases prior : ∃ i, j < i ∧ i < l ∧ User r.state i 0
    · obtain ⟨i,ji,il,visit⟩ := prior
      exact ih i il ji (by omega) visit
    · exact ⟨l,by omega,start,lo,fun i ji il visit => prior ⟨i,ji,il,visit⟩,stop,
        (servicePid p.kernel (p.cov.mono (by omega)) stop).trans
          (servicePid p.kernel (p.cov.mono (by omega)) start).symm⟩

theorem Horizon.noCall (p : Horizon r k t) (lt : j < t)
    (nmi : NmiDeliveredAt r.env r.signals r.initial j) :
    ¬ Call large r.state 0 j := by
  obtain ⟨_,_,_,_,_,_,ip,_⟩ := nmiReturns_at_two rfl
    p.kernel.ingress.robustness.interrupts.nmiReturns r.boot (p.cov.mono lt) nmi
  intro call
  exact (by decide : KernelLinkMap.pinned.nmiIretqPc ≠ large.lstarRip)
    (ip.symm.trans call.2.2.2.1)

theorem Horizon.callResume (p : Horizon r k t) (view : ViewAt r k t)
    (lo : k ≤ j) (hi : l ≤ t) (call : Call large r.state 0 j)
    (next : Next r.state 0 j l) : ServiceCallResume r.state 0 j l := by
  have ord := next.order
  rcases view.serviceResume j l lo (by omega) next with immediate | ⟨irq,_⟩ | ⟨_,ret⟩
  · have user := next.stop.1
    rw [immediate,call.2.2.1] at user
    contradiction
  · exact (p.noCall (by omega) irq call).elim
  · exact ret

end JobChannel.HTTPS.Agent.ServiceElf.Transport
