import Harness.Proofs.ProcessServiceCallsStages
import Harness.Proofs.HighMainProtectedSpec

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open _root_.Harness.Spec.Headline
open _root_.Harness.Proofs.ProcessScrub (Scratch)
open JobChannel.Startup
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def PostEdge : Prop :=
  ∀ {r : KernelRun} {k t i : Nat} {s u : Slot.CPU},
    ServiceTrace.Run r k t → ServiceTrace.Live r k t i s →
    CertStep s u → ProtectedWrite s u →
    u.RIP = pcAt ServiceSite.post → Scratch u →
    ServiceTrace.Stage r k t i fun j => ServiceTrace.EnterPost r k t j u

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
