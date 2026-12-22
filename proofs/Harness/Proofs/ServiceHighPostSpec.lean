import Harness.Proofs.AppWalkPost

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost

open Kernel.Spec.Guarantees
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Controller (Edition)
open JobChannel.CoreTransfer
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def Run : Prop :=
  ∀ {r : KernelRun} {ed : Edition} {k n t : Nat} {z : Socket}
    {root caller s : Slot.CPU} {loop : Main.Loop} {wire : Bytes},
    PinnedRun r ed → Horizon r k t → FirstUser r.state k → ViewAt r k t →
    TlsLibraryContractAt r t → ExecutesForms r t → Dispatches r k t → SendReturns r t →
    Linked r k n t (AppWalk.config r k) z s → AppWalk.Resting r k z s →
    Code.Posting root caller s (Main.bootKey r k) loop wire →
    WireFromTls r t ∨ ∃ m y u raw, n < m ∧ Linked r k m t (AppWalk.config r k) y u ∧
      AppWalk.PostReturn s u y raw

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost
