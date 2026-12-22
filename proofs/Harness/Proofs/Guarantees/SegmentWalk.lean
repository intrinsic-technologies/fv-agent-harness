import Harness.Proofs.ProcessScrubHelper
import Harness.Proofs.ProcessScrubQuiet
import Harness.Proofs.ProcessServiceCallsAdvance
import Harness.Proofs.ProcessServiceCallsStages

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SegmentTLS
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSlot (pcAt)
open _root_.Harness.Proofs.ProcessScrub
open _root_.Harness.Proofs.ServiceObservable (arrival_iff)
open _root_.Harness.Spec.Runtime (large)
open Kernel.Spec.Guarantees.ProcessView (Call)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k t i j : Nat} {s u : Slot.CPU}

theorem ordinary (before : Boundary r j s) (after : Boundary r (j+1) u)
    (safe : Code.PreservesPrivate s u) (target : ProtectedTarget u)
    (_p : Horizon r k t) (_jt : j < t) (step : CertStep s u) : HelperStep r k t j := by
  have miss : ¬ Call large r.state 0 j := by
    intro call
    have user := after.user.1
    rw [call.2.2.1] at user
    contradiction
  have basic : BasicStep r k t j := by
    refine ⟨fun h => (miss h).elim,fun h => (miss h).elim,fun h => (miss h).elim,?_,
      fun hit => (target.2.1 (after.rip.symm.trans (arrival_iff.mp hit).2.2)).elim⟩
    intro _ _ _ _ _ _
    exact ⟨Bool.eq_false_iff.mpr (fun hit =>
      target.1 (after.rip.symm.trans (arrival_iff.mp hit).2.2)),
      .inr ⟨s,u,before.projection,after.projection,safe⟩⟩
  refine HelperStep.noCall ⟨Step.ofFrame basic (fun _ away _ => (away after.user).elim),?_⟩ miss ?_
  · intro hit same
    exact target.2.2 (after.rip.symm.trans (arrival_iff.mp hit).2.2)
      ((after.projection.regs 7 (by decide)).symm.trans same)
  · intro _
    have pc : (r.state j).cpu.RIP = s.RIP := before.rip
    rw [pc]
    exact ⟨step.region,certLow step⟩

theorem helperThrough (run : ServiceTrace.Run r k t) (walk : ProtectedWalk s u)
    (away : s.RIP ≠ pcAt ServiceSite.post) (ki : k ≤ i) (it : i ≤ t) (b : Boundary r i s) :
    ServiceTrace.Through (HelperStep r k t) (HelperCut r) i t fun l => Boundary r l u := by
  revert away ki it b
  induction walk generalizing i with
  | nil =>
    intro _ _ it b
    exact .inr ⟨i,Nat.le_refl _,it,fun _ lo hi => False.elim (by omega),b⟩
  | @cons s u v step safe target rest ih =>
    intro away ki it b
    rcases ServiceTrace.advanceThrough run.horizon run.view run.forms step.service ki it b with
      ⟨retry,last⟩ | ⟨j,ij,_,retry,jt,before,after⟩
    · exact .inl ⟨fun l il lt => HelperStep.retry (retry l il lt) step,
        HelperCut.ofStep certQuiet step away last⟩
    · have append {l : Nat} (tail : ServiceTrace.During (HelperStep r k t) (j+1) l) :
          ServiceTrace.During (HelperStep r k t) i l := by
        intro m im ml
        rcases Nat.lt_trichotomy m j with early | rfl | late
        · exact HelperStep.retry (retry m im early) step
        · exact ordinary before after safe.keep target run.horizon jt step
        · exact tail m late ml
      rcases ih (i := j+1) target.2.1 (by omega) jt after with
        ⟨tail,stop⟩ | ⟨l,jl,lt,tail,back⟩
      · exact .inl ⟨append tail,stop⟩
      · exact .inr ⟨l,by omega,lt,append tail,back⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SegmentTLS
