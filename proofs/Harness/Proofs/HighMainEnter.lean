import Harness.Proofs.HighMainEnterSpec
import Harness.Proofs.ProcessServiceCallsLive
import Harness.Proofs.ProcessScrubPhysical
import Harness.Proofs.ProcessTlsEntrySpEdges

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Startup
open _root_.Harness.Spec.Headline
open _root_.Harness.Proofs.ServiceObservable (serviceUser_iff arrival_iff)
open _root_.Harness.Proofs.ProcessScrub
open ServiceTrace (AdvanceThrough Live During)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

private theorem liveAtPost {r : KernelRun} {k t j : Nat} {s u : Slot.CPU}
    (live : Live r k t j s) (lt : j < t) (after : Boundary r (j+1) u)
    (ip : u.RIP = pcAt ServiceSite.post) (scratch : Scratch u) :
    Live r k t (j+1) u := by
  refine ⟨⟨Nat.le_trans live.lo (Nat.le_succ _),lt,after,?_,scratch⟩,?_⟩
  · intro m km mj call
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ mj) with early | rfl
    · exact live.history m km early call
    · have user := after.user.1
      rw [call.2.2.1] at user
      contradiction
  · obtain ⟨a,ka,aj,start,prior⟩ := live.launch
    refine ⟨a,ka,Nat.lt_succ_of_lt aj,start,?_⟩
    rintro ⟨m,am,mj,wipe,ptr⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ mj) with early | rfl
    · exact prior ⟨m,am,early,wipe,ptr⟩
    · have hit := after.rip.symm.trans (arrival_iff.mp wipe).2.2
      exact (by decide : pcAt ServiceSite.post ≠ pcAt ServiceSite.erase) (ip.symm.trans hit)

theorem postEdge (advance : AdvanceThrough) (quiet : CertQuiet) : PostEdge := by
  intro r k t i s u run live step write ip scratch
  rcases advance run.horizon run.view run.forms step.service live.lo live.hi live.here with
    ⟨retry,last⟩ | ⟨j,ij,hi,retry,jt,before,after⟩
  · refine .inl ⟨fun l il lt => (Step.retry (k := k) (t := t) (retry l il lt)).1,?_⟩
    apply Cut.quiet
    intro call
    exact quiet (last (serviceUser_iff.mp call.1)) step call
  · have earlier : During (Regular r k t) i j := fun l il lj => Step.retry (retry l il lj)
    have source := live.transport ij hi earlier before live.scratch
    refine .inr ⟨j,ij,hi,fun l il lj => (earlier l il lj).1,
      liveAtPost source jt after ip scratch,?_,?_⟩
    · exact arrival_iff.mpr
        ⟨serviceUser_iff.mpr before.user,
          serviceUser_iff.mpr after.user,after.rip.trans ip⟩
    · intro complete
      exact Step.ordinaryOf before after (by rw [ip]; decide) (.inl write.keep) (fun _ => complete)
        run.horizon jt (certLow step) write.store (TlsEntrySp.Observation.offset after ip)
        step.service

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
