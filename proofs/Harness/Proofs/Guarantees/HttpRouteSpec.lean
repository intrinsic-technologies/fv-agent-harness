import Harness.Proofs.Guarantees.AuthorizeSend
import Harness.Proofs.ServiceMainResponse
import Harness.Proofs.ServiceDecodeMemory
import Harness.Proofs.ServiceStepsWindow

set_option autoImplicit false
namespace Harness.Proofs.ServiceObservable.HttpRoute

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def Post (r : KernelRun) (k n : Nat) (key : Bytes) (P : Nat → Slot.CPU → Prop) : Prop :=
  ∀ {m : Nat} {root caller s : Slot.CPU} {loop : Main.Loop} {wire : Bytes}
      {earlier : List TlsExchange},
    Code.Supplies root → Decode.Loaded root.external →
    Code.Posting root caller s (some key) loop wire → P m s →
    tlsAttempts r k m = earlier ++ [{tick := k+m, body := wire}] →
    ∃ l x, m ≤ l ∧ l ≤ n ∧ tlsAttempts r k l = earlier ++ [x] ∧
      x.tick = k+m ∧ x.body = wire ∧ SendOrder r key x ∧
      (l = n ∨ ∃ u, P l u ∧ Code.Response root u (some key) loop (Http.response x.reads.reverse) ∧
        Http.response x.reads.reverse ≠ [] ∧ Pipes.taken r k l .request = Pipes.taken r k m .request)

end Harness.Proofs.ServiceObservable.HttpRoute
