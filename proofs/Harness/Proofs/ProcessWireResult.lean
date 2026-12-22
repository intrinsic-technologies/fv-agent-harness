import Harness.Proofs.ProcessTransportCursorBell
import Harness.Proofs.ProcessWireCalls
import Harness.Proofs.ProcessPinned
import Kernel.Proofs.ProcessTxReceipt

namespace Harness.Proofs.ProcessWire
open Harness.Spec.Runtime Harness.Spec.Headline JobChannel.HTTPS.Agent
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Statement
open Kernel.Proofs.Direct
open Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

variable {r : KernelRun} {j l t m : Nat}

theorem submitted_bell (kernel : JobChannel.HTTPS.Agent.Kernel) (cov : r.Covered t)
    (sim : Kernel.Proofs.Refinement.Match r.env r.signals r.initial)
    (next : ProcessView.Next r.state 0 j l) (le : m ≤ t)
    (posted : Clean.Submitted r.env r.signals r.initial j m) : Bell r j m := by
  obtain ⟨k,lo,hi,post⟩ := posted
  apply Classical.byContradiction
  intro none
  have quiet : Quiet (Kernel.Proofs.Checked.Execution.obsWith r.env r.signals r.initial) j k := by
    intro d jd dk
    have under := cov.mono (show d+1 ≤ t by omega)
    rw [← sim.obs under]
    change Tx.txDoorbellWrites (r.obs d) = []
    apply Classical.byContradiction
    intro bell
    rcases Nat.eq_or_lt_of_le jd with same | strict
    · subst d
      obtain ⟨_,_,_,pub,_⟩ := (kernel.step r j under).authority.1 bell
      have bad := next.start.1.symm.trans pub.1.1
      contradiction
    exact none ⟨d,strict,by omega,bell⟩
  have eq := quiet.count (Nat.le_of_lt lo)
  unfold OnePost at post
  rw [eq] at post
  omega

theorem returned (kernel : JobChannel.HTTPS.Agent.Kernel)
    (tail : ProcessSwitch.AnswerReturns r.world r.env r.signals r.initial)
    (cov : r.Covered t) (next : ProcessView.Next r.state 0 j l) (le : l ≤ t)
    (call : ProcessView.Call large r.state 0 j) (nr : ProcessView.nr r.state j = 34)
    (size : (regRsi (r.state j).cpu).toNat ≤ 1514) :
    let ok := regRax (r.state l).cpu = regRsi (r.state j).cpu
    (ok → Bell r j l) ∧ (Bell r j l → ok ∨ NoBell r l t) := by
  have boot : Booted pin r.world r.env r.initial := by
    rw [pin_eq_pinned]
    exact r.boot
  have sim := ProcessBoundary.replay (sig := r.signals) boot
  have under := cov.mono le
  have entered : ProcessView.Call pin r.state 0 j := by rw [pin_eq_pinned]; exact call
  obtain ⟨m,jm,ml,silent,out⟩ := Clean.receipt boot tail under next entered nr
  have start : r.state j = _ := sim.state (under.mono (Nat.le_of_lt next.order))
  have finish : r.state l = _ := sim.state under
  have frames := ProcessKernel.frames kernel cov
  dsimp only
  rcases out with ⟨quiet,error⟩ | ⟨posted,answer⟩
  · constructor
    · intro ok
      rw [finish,start] at ok
      rw [start] at size
      exact (Nat.not_lt_of_ge size (ok ▸ error)).elim
    · rintro ⟨d,lo,hi,bell⟩
      have req := (first_bell frames next le lo hi bell).2.1
      refine (bell ?_).elim
      have obs : r.obs d = _ := sim.obs (under.mono hi)
      rw [obs]
      rcases Nat.lt_or_ge d m with before | later
      · exact quiet d (Nat.le_of_lt lo) before
      apply silent d later hi
      intro i mi id
      have kernelMode := (req.2.2.2.2 i (by omega) id).1
      have atI : r.state i = _ := sim.state (under.mono (by omega : i ≤ l))
      rw [atI] at kernelMode
      exact kernelMode
  · obtain ⟨d,lo,hi,bell⟩ := submitted_bell kernel cov sim next (Nat.le_trans ml le) posted
    refine ⟨fun _ => ⟨d,lo,Nat.lt_of_lt_of_le hi ml,bell⟩,fun _ => ?_⟩
    rcases answer with success | down
    · exact .inl (by rw [finish,start]; exact success)
    have offline : Tx.nicOffline KernelLinkMap.pinned (r.state m) := by
      have atM : r.state m = _ := sim.state (under.mono ml)
      rw [atM]
      exact down
    have total := count_after_bell frames next le lo hi ml bell
    exact .inr fun u hu ht =>
      (offline_after_post kernel bell hi offline total (Nat.le_trans ml hu) (cov.mono ht)).2.2

end Harness.Proofs.ProcessWire
