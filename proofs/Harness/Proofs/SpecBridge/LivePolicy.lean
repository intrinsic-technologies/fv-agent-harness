import Harness.Spec.Agent.LivePolicy
import Harness.Proofs.BootInductTraceTransport

set_option autoImplicit false

namespace Harness.Proofs.SpecBridge.LivePolicy

open Kernel.Spec.Execution JobChannel.HTTPS.Agent

theorem livePolicy_iff (r : KernelRun) (t : Nat) :
    Harness.Spec.Confinement.LivePolicy r t ↔
      JobChannel.HTTPS.Agent.BootInduct.LivePolicy r t :=
  ⟨fun h => ⟨h.valid, h.net, h.roles, h.pipes⟩,
   fun h => ⟨h.valid, h.net, h.roles, h.pipes⟩⟩

end Harness.Proofs.SpecBridge.LivePolicy
