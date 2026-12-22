import Harness.Proofs.ProcessCoreExecute

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessCore
open X86.Machine JobChannel.Startup
open _root_.Harness.Proofs.ProcessSlotTransport
open Harness.Spec.Runtime

def ControllerSites : Prop :=
  ∃ forms : ∀ {home : Window.Home} {live : Window.Present},
      Bindings → Bindings → (Nat → Bool) → Virtual.Cpu home live → List UInt8 → (Nat → Bool) → Prop,
    SlotTransportFor forms ∧ ∀ r : KernelRun, Supported r forms

end JobChannel.HTTPS.Agent.ProcessCore
