import Harness.Proofs.Guarantees.HttpRouteReady
import Harness.Proofs.Guarantees.AuthorizeSend
import Harness.Proofs.Guarantees.ReplyHistoryParsed
import Harness.Proofs.AppWalkPost
import Harness.Proofs.ProcessServiceCallsExit

set_option autoImplicit false
namespace Harness.Proofs.ServiceObservable.HttpRoute

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def Outcome (r : KernelRun) (k n m : Nat) (key wire : Bytes)
    (earlier : List TlsExchange) (s : Slot.CPU) : Prop :=
  ∃ l x, m ≤ l ∧ l ≤ n ∧ tlsAttempts r k l = earlier ++ [x] ∧
    x.tick = k+m ∧ x.body = wire ∧ SendOrder r key x ∧
    ((l = n ∧ PostCallsExit r (k+m) (k+l)) ∨
      ∃ y u raw, m < l ∧ PostCalls r (k+m) (k+l) ∧
        JournalLinked (k+l) r k l (k+n) (AppWalk.config r k) y u ∧
        AppWalk.PostReturn s u y raw ∧ ReplyHistory.Parsed r x (k+l-1) raw)

def Run (r : KernelRun) (k n : Nat) (key : Bytes) : Prop :=
  ∀ {m : Nat} {root caller s : Slot.CPU} {loop : Main.Loop} {wire : Bytes}
      {earlier : List TlsExchange},
    Code.Posting root caller s (some key) loop wire → Ready r k n m s →
    tlsAttempts r k m = earlier ++ [{tick := k+m, body := wire}] →
    Outcome r k n m key wire earlier s

end Harness.Proofs.ServiceObservable.HttpRoute
