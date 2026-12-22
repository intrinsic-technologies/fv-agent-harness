import Harness.Proofs.Guarantees.AuthorizeSend
import Harness.Proofs.ServiceDecode
import Harness.Spec.Headline.Run

set_option autoImplicit false
namespace Harness.Proofs.ServiceObservable

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.Harness (Frame)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf

structure Admitted (r : KernelRun) (k : Nat) (used : Bytes) (s : Main.Loop)
    (q : Bytes) (x : TlsExchange) : Prop where
  consumed : used ++ (Frame.request q).bytes <+: Pipes.taken r k (x.tick-k) .request
  body : (History.check s.history q).2 = x.body
  nonempty : x.body ≠ []
  charge : x.body.length ≤ s.remaining

inductive Turns (r : KernelRun) (k : Nat) (key : Bytes) :
    List TlsExchange → Bytes → Main.Loop → Prop where
  | initial (began) : Turns r k key [] [] (Main.start began)
  | advance {earlier used s q x next body}
      (prev : Turns r k key earlier used s)
      (admission : Admitted r k used s q x) (calls : SendOrder r key x)
      (reply : History.reply Decode.fn (History.check s.history q).1
        (Http.response x.reads.reverse) = (next,body))
      (ok : body ≠ []) :
      Turns r k key (earlier ++ [x]) (used ++ (Frame.request q).bytes)
        (s.booked next x.body)

inductive Path (r : KernelRun) (k : Nat) (key : Bytes) : List TlsExchange → Prop where
  | between {earlier used s} (prev : Turns r k key earlier used s) :
      Path r k key earlier
  | pending {earlier used s q x} (prev : Turns r k key earlier used s)
      (admission : Admitted r k used s q x) (calls : SendOrder r key x) :
      Path r k key (earlier ++ [x])

def KeyedPath : Prop :=
  ∀ (r : KernelRun) (ed : JobChannel.Controller.Edition), PinnedRun r ed →
    ∀ k n, Kernel.Spec.Guarantees.FirstUser r.state k → r.Covered (k+n) →
      TlsLibraryContractAt r (k+n) → ∀ key, Main.bootKey r k = some key →
        Path r k key (tlsAttempts r k n)

end Harness.Proofs.ServiceObservable
