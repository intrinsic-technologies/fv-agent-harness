import Harness.Proofs.AppWalkTerminal
import Harness.Proofs.ProcessScrubIssue
import Harness.Proofs.ProcessServiceCallsStages
import Harness.Proofs.ProcessTransportBioGuest
import Harness.Proofs.ProcessTransportCursorLift

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.ServiceObservable
open JobChannel.Gate JobChannel.CoreTransfer
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

theorem traceExit (observe : ServiceTrace.Dispatch) : ServiceTrace.Exit := by
  intro r k t i s rc run visit launch finished
  have h := exiting observe run.horizon run.view run.dispatch visit.lo visit.hi
    visit.here finished.site finished.nr
  have noOutput {n : BitVec 64} {read clock buffer : Prop} (num : n = 25) :
      (n = 0 → read) ∧ (n = 32 → clock) ∧ (n = 33 ∨ n = 35 → buffer) := by
    subst n
    exact ⟨fun eq => absurd eq (by decide), fun eq => absurd eq (by decide),
      fun eq => absurd eq (by decide)⟩
  refine .inl ⟨?_,?_⟩
  · intro j lo hi
    have gap : User r.state j 0 → ¬ User r.state (j+1) 0 :=
      fun user => (h.step j lo hi user).2.1
    have issue : ServiceTrace.Issue r j := by
      intro call
      have b := (h.step j lo hi ⟨call.1,call.2.1⟩).1
      refine ⟨?_,s,b,?_⟩
      · rw [b.number (i := 25) finished.nr]
        decide
      · unfold ServiceTrace.Destinations
        exact noOutput finished.nr
    have heap : LibFields.HeapIssue r j := by
      intro call
      have b := (h.step j lo hi ⟨call.1,call.2.1⟩).1
      have number : Kernel.Spec.Machine.gpr
          (_root_.Harness.Spec.ServiceSecurity.slotCpu r j) 0 = 25 :=
        (b.liftGpr 0).trans finished.nr
      unfold LibFields.Destination
      exact noOutput number

    refine (_root_.Harness.Proofs.ProcessScrub.Step.suspended (k := k) (t := t)
      gap issue ?_ heap (fun user _ _ =>
        .inl ⟨s,(h.step j lo hi user).1,.inr (codeAt finished.site Ops.pinned1b)⟩)).1
    intro call _ l lt le
    exact (h.step j lo hi ⟨call.1,call.2.1⟩).2.2 call l lt (by omega)
  · intro atCall
    obtain ⟨a,lo,lt,consumed⟩ := launch
    have b := h.final (serviceUser_iff.mp atCall.1)
    exact ⟨a,lo,Nat.lt_of_lt_of_le lt visit.hi,consumed,s,b.projection,visit.scratch,
      .inr ⟨rc,finished⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
