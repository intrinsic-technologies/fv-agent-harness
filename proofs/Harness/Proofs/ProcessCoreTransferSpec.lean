import Harness.Proofs.ProcessCoreInterfaces

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessCore
open X86.Machine Harness.Spec.Runtime JobChannel.Startup JobChannel.Controller
open _root_.Harness.Proofs.ProcessSlotTransport

def ControllerTransfers : Prop :=
  ∀ {r : KernelRun} {k n : Nat} {ed : Edition}
    {forms : ∀ {home : Window.Home} {live : Window.Present},
      Bindings → Bindings → (Nat → Bool) → Virtual.Cpu home live → List UInt8 → (Nat → Bool) → Prop},
    Scheduled r k n → SlotTransportFor forms → Supported r forms → TransferVisits r k n ed

end JobChannel.HTTPS.Agent.ProcessCore
