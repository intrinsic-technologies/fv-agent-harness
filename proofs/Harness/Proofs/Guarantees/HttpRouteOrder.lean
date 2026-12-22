import Harness.Proofs.Guarantees.HttpRouteBlocks
import Harness.Proofs.Guarantees.HttpRouteSpec

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ServiceObservable.HttpRoute

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n m l : Nat} {key wire : Bytes}
    {earlier : List TlsExchange} {hs bs : List TlsWrite} {blocks : List Bytes}

def Current (r : KernelRun) (k l start : Nat) (key wire : Bytes)
    (earlier : List TlsExchange) : Prop :=
  ∃ x, tlsAttempts r k l = earlier ++ [x] ∧ x.tick = start ∧ x.body = wire ∧ SendOrder r key x

theorem Current.quiet (old : Current r k l (k+m) key wire earlier)
    (le : l ≤ n) (silent : JournalQuiet r (k+l) (k+n)) :
    Current r k n (k+m) key wire earlier := by
  unfold Current at *
  rw [silent.same le]
  exact old

theorem readOrder (record : tlsAttempts r k l = earlier ++
      [{tick := k+m, body := wire, writes := bs.reverse ++ hs.reverse}])
    (first : PaidWrites r (k+m) (Http.header key wire.length) hs [])
    (last : PaidWrites r (k+m) wire bs [])
    (reads : ReadSpan r (k+l) (k+n) blocks) :
    ∃ x, tlsAttempts r k n = earlier ++ [x] ∧ x.tick = k+m ∧ x.body = wire ∧
      SendOrder r key x ∧ x.reads.reverse = blocks := by
  refine ⟨_,reads.recorded record,rfl,rfl,.sent ?_ first last,?_⟩
  · simp only [List.reverse_append,List.reverse_reverse]
  · simp only [List.append_nil,List.reverse_reverse]

end Harness.Proofs.ServiceObservable.HttpRoute
