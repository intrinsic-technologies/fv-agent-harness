import Harness.Proofs.Guarantees.ReplyHistoryPhysical
import Harness.Proofs.Guarantees.AuthorizeJournal
import Harness.Proofs.HighMainStable

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ReplyHistory

open Kernel.Spec.Guarantees.ProcessView (User)
open Harness.Spec.Headline
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open ServiceObservable
open ServiceObservable.OnlineHistory (SentQuiet TakenQuiet StartAtCuts)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n i j : Nat}

theorem pipes (sent : SentQuiet) (taken : TakenQuiet)
    (run : HighMain.Run r k (k+n)) (user : User r.state (k+i) 0)
    (lo : i ≤ j) (hi : j ≤ n) (calls : PostCallsExit r (k+i) (k+j)) :
    Pipes.sent r k j .reply = Pipes.sent r k i .reply ∧
    Pipes.taken r k j .request = Pipes.taken r k i .request := by
  have view := run.view
  change ServiceView r k (k+n-k) at view
  rw [Nat.add_sub_cancel_left] at view
  obtain ⟨who,journal,_⟩ := view.pipes
  exact ⟨sent run.horizon.kernel run.horizon.cov journal lo hi user calls.noWrite,
    taken run.horizon.kernel run.horizon.cov journal lo hi user calls.noRead⟩

theorem boot (start : StartAtCuts) (sent : SentQuiet) (taken : TakenQuiet)
    (run : HighMain.Run r k (k+n)) : Boot r k n (HeaderAt r k n) := by
  have initial : User r.state (k+0) 0 := run.view.launch.first
  have atStart {m : Nat} (le : m ≤ n) (calls : HighMain.StartupCalls r k (k+m)) :
      Pipes.sent r k m .reply = Pipes.sent r k 0 .reply ∧
      Pipes.taken r k m .request = Pipes.taken r k 0 .request := by
    have view := run.view
    change ServiceView r k (k+n-k) at view
    rw [Nat.add_sub_cancel_left] at view
    obtain ⟨_,journal,_⟩ := view.pipes
    exact ⟨sent run.horizon.kernel run.horizon.cov journal (Nat.zero_le m) le initial calls.noWrite,
      taken run.horizon.kernel run.horizon.cov journal (Nat.zero_le m) le initial calls.noRead⟩
  rcases start run with ⟨_,calls⟩ | ⟨m,root,u,began,le,link,rest,supply,loaded,header,empty⟩
  · exact .inl (atStart (Nat.le_refl _) calls).1
  have same := atStart le link.calls
  have attempts := JournalQuiet.same (k := k) (n := 0) (m := m) link.quiet (Nat.zero_le _)
  refine .inr ⟨m,le,?_,same.1,same.2,attempts⟩
  exact ⟨root,u,Main.start began,⟨{},⟨link.toBoundary,link.reach,link.bound,
    fun _ lo hi => by omega,.empty⟩,rest⟩,supply,loaded,rfl,header,empty⟩

end Harness.Proofs.ReplyHistory
