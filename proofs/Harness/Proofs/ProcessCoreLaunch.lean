import Harness.Proofs.ProcessCoreInterfaces
import Kernel.Proofs.ProcessLaunchVisit

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ProcessCore
open X86.Machine Harness.Spec.Runtime
open JobChannel.Startup JobChannel.Controller
open _root_.Harness.Proofs.ProcessSlotTransport
open Kernel.Proofs.Direct.ProcessLaunch

def ControllerStartup : Prop :=
  ∀ {r : KernelRun} {k n : Nat} {ed : Edition}
    {forms : ∀ {home : Window.Home} {live : Window.Present},
      Bindings → Bindings → (Nat → Bool) → Virtual.Cpu home live → List UInt8 → (Nat → Bool) → Prop},
    FreshVisits → Scheduled r k n → r.world.elfController = Built.image ed →
    SlotTransportFor forms → Supported r forms → InitialSend r k n ed

end JobChannel.HTTPS.Agent.ProcessCore
