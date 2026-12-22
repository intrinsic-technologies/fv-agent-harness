import Harness.Proofs.ProcessTransportPollTailInterface

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter Kernel.Spec.Platform

def TailReplay : Prop :=
  ∀ {r : KernelRun} {k t : Nat} {cfg : FilterConfig},
    Horizon r k t → Simulates r k t → ViewAt r k t → Dispatches r k t →
    SendReturns r t → TailCall r k t cfg

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
