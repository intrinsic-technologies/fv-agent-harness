import Harness.Proofs.Guarantees.AuthorizeStartSpec
import Harness.Proofs.Guarantees.AuthorizeJournal
import Harness.Proofs.Guarantees.OnlineHistoryTakenSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ServiceObservable.OnlineHistory

open Harness.Spec.Headline
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

private theorem emptyJournal {r : KernelRun} {k n : Nat}
    (quiet : JournalQuiet r k (k+n)) : tlsAttempts r k n = [] :=
  JournalQuiet.same (n := 0) quiet (Nat.zero_le n)

theorem physicalBoot (start : StartAtCuts) (taken : TakenQuiet) : PhysicalBoot := by
  intro r k n key run enabled
  rcases start run with ⟨silent,_⟩ | ⟨m,root,u,began,hi,last,rest,supply,loaded,head,empty⟩
  · exact .inl (emptyJournal silent)
  rw [enabled] at head
  have fresh : JournalLinked (k+m) r k m (k+n) (AppWalk.config r k) {} u :=
    ⟨last.toBoundary,last.reach,last.bound,fun _ a b => by omega,.empty⟩
  refine .inr ⟨m,root,u,began,hi,⟨_,fresh,rest⟩,supply,loaded,head,empty,?_,
    emptyJournal last.quiet⟩
  have view := run.view
  unfold ViewAt at view
  rw [Nat.add_sub_cancel_left] at view
  obtain ⟨_,history,_⟩ := view.pipes
  exact taken (r := r) (k := k) (n := n) (i := 0) (l := m) run.horizon.kernel
    run.horizon.cov history (Nat.zero_le _) hi view.launch.first last.calls.noRead

end Harness.Proofs.ServiceObservable.OnlineHistory
