import Harness.Proofs.Guarantees.OnlineHistoryPhysicalSpec
import Harness.Proofs.Guarantees.OnlineHistoryTakenSpec
import Harness.Proofs.Guarantees.OnlineHistorySentSpec
import Harness.Proofs.Guarantees.AuthorizeJournal
import Harness.Proofs.HighMainRejectWalkSpec
import Harness.Proofs.ProcessServiceCallsExit

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ServiceObservable.OnlineHistory

open Harness.Spec.Headline
open Harness.Proofs.Headline.Transport (Socket)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n i j : Nat} {s u : Slot.CPU} {z : Socket}

abbrev Link (r : KernelRun) (k n i : Nat) (z : Socket) (s : Slot.CPU) :=
  JournalLinked (k+i) r k i (k+n) (AppWalk.config r k) z s

theorem resume (before : Link r k n i z s) (bound : k+j ≤ k+n)
    (visit : Boundary r (k+j) u) : Link r k n j z u :=
  ⟨visit, before.reach, bound, fun _ lo hi => by omega, PostCalls.empty⟩

theorem noRead (preserve : TakenQuiet) (run : HighMain.Run r k (k+n))
    (start : Link r k n i z s) (lo : i ≤ j) (hi : j ≤ n)
    (none : ∀ h, k+i ≤ h → h < k+j →
      Kernel.Spec.Guarantees.ProcessView.Call Harness.Spec.Runtime.large r.state 0 h →
      Kernel.Spec.Guarantees.ProcessView.nr r.state h ≠ 0 ∧
      Kernel.Spec.Guarantees.ProcessView.nr r.state h ≠ 2) :
    Pipes.taken r k j .request = Pipes.taken r k i .request := by
  obtain ⟨who, hist, _⟩ := run.view.pipes
  rw [Nat.add_sub_cancel_left] at hist
  exact preserve run.horizon.kernel run.horizon.cov hist lo hi start.user none

theorem noWrite (preserve : SentQuiet) (run : HighMain.Run r k (k+n))
    (start : Link r k n i z s) (lo : i ≤ j) (hi : j ≤ n)
    (calls : PostCalls r (k+i) (k+j)) :
    Pipes.sent r k j .reply = Pipes.sent r k i .reply := by
  obtain ⟨who, hist, _⟩ := run.view.pipes
  rw [Nat.add_sub_cancel_left] at hist
  exact preserve run.horizon.kernel run.horizon.cov hist lo hi start.user
    (PostCallsExit.ofLive calls).noWrite

theorem ordinary (walk : HighMain.JournalWalk) (preserve : TakenQuiet) : Ordinary := by
  intro run k n i a b z facts link path last
  rcases walk facts link.bound link.toBoundary path last with ⟨quiet, _⟩ |
      ⟨j, le, hi, visit, quiet, calls, _, _⟩
  · have := link.bound
    exact .inl (quiet.same (by omega))
  exact .inr ⟨j, le, resume link hi visit,
    noRead preserve facts link le (by omega) calls.noRead, quiet.same le⟩

end Harness.Proofs.ServiceObservable.OnlineHistory
