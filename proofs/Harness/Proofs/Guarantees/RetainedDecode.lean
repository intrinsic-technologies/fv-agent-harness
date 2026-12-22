import Harness.Proofs.ServiceDecode
import Harness.Spec.Service.Observable

set_option autoImplicit false
namespace Harness.Proofs.ServiceObservable

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent.ServiceElf

def Retained : Prop :=
  ∀ raw : Bytes, (Decode.fn raw).1 ≠ [] →
    ProviderHistory.retained raw = some (Decode.fn raw).2

end Harness.Proofs.ServiceObservable
