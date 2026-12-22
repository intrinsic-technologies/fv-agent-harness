import Harness.Proofs.Guarantees.OnlineHistoryEdgesSpec
import Harness.Proofs.Guarantees.AuthorizeJournal
import Harness.Proofs.ProcessTransportCursorJournalWalk
import Harness.Proofs.ProcessTransportCursorJournalClock
import Harness.Proofs.ProcessTransportCursorForms
import Harness.Proofs.ProcessTransportCursorLift

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ServiceObservable.OnlineHistory

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state

private theorem lastEdge {s u : Slot.CPU} (path : CertWalk s u) :
    s = u ∨ ∃ a, CertWalk s a ∧ CertStep a u := by
  induction path with
  | nil => exact .inl rfl
  | cons edge _ ih =>
    rcases ih with rfl | ⟨a, pre, last⟩
    · exact .inr ⟨_, .nil _, edge⟩
    · exact .inr ⟨a, .cons edge pre, last⟩

private theorem observedBody {r : KernelRun} {j : Nat} {root caller u : Slot.CPU}
    {key : Option Bytes} {loop : Main.Loop} {wire : Bytes}
    (visit : Boundary r j u) (posted : Code.Posting root caller u key loop wire) :
    postBody r j = wire := by
  change serviceBytes r j (gpr (Slot.cpu r j) 6) (dword (Slot.cpu r j) 2).toNat = wire
  rw [dword, visit.liftGpr 6, visit.liftGpr 2]
  change serviceBytes r j (gpr u 6) (dword u 2).toNat = wire
  rw [posted.ready.input.count]
  apply serviceBytes_of_resident
  intro i lt
  exact (visit.bytes _).trans (posted.ready.input.wire.src.data i lt)

theorem postArrival : PostArrival := by
  intro r k n i z root caller s u loop wire run start safe path posted
  have pc := posted.call.frame.rip
  rcases lastEdge path with rfl | ⟨a, pre, last⟩
  · exact (safe.1 pc).elim
  have sim : Simulates r k (k+n) :=
    fun {_ _} edge => run.horizon.simulates run.view run.forms edge
  rcases start.walkQuiet run.horizon sim pre last.source with cut | ⟨j, ij, link, _⟩
  · exact .inl cut
  rcases link.retryProtected run.horizon (P := fun h => Boundary r (h+1) u)
      (fun h lo => sim last h (by omega)) with cut | ⟨m, jm, lt, issue, visit, _⟩
  · exact .inl cut
  have entry : serviceArrival r (k+m) ServiceSite.post = true :=
    arrival_iff.mpr ⟨serviceUser_iff.mpr issue.user, serviceUser_iff.mpr visit.user,
      visit.agree.regs.rip.symm.trans pc⟩
  refine .inr ⟨m+1, by omega,
    ⟨visit, issue.reach, lt, fun _ lo hi => by omega, .empty⟩, issue.calls.ordinary visit.user, ?_⟩
  have recorded := journalPost entry
  rw [observedBody visit posted, issue.quiet.same (Nat.le_trans ij jm), Nat.add_assoc k m 1] at recorded
  exact recorded

theorem admissionClock : AdmissionClock := by
  intro r k n i z s x a run link call
  exact link.clock run.horizon run.view run.dispatch call

end Harness.Proofs.ServiceObservable.OnlineHistory
