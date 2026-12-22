import Harness.Proofs.ProcessCoreEmissions
import Harness.Proofs.ProcessCoreInterfaces

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ProcessCore
open X86.Machine Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Execution Harness.Spec.Runtime
open JobChannel.Startup JobChannel.Controller
open _root_.Harness.Proofs.ProcessSlotTransport
open Kernel.Proofs.Direct.ProcessLaunch

def ControllerDispatch : Prop :=
  ∀ {r : KernelRun} {k n : Nat} {ed : Edition}
    {forms : ∀ {home : Window.Home} {live : Window.Present},
      Bindings → Bindings → (Nat → Bool) → Virtual.Cpu home live → List UInt8 → (Nat → Bool) → Prop},
    Scheduled r k n → SlotTransportFor forms → Supported r forms →
      TransferVisits r k n ed → DispatchWalk r k n ed

theorem assemble
    {forms : ∀ {home : Window.Home} {live : Window.Present},
      Bindings → Bindings → (Nat → Bool) → Virtual.Cpu home live → List UInt8 → (Nat → Bool) → Prop}
    (fresh : FreshVisits) (transport : SlotTransportFor forms)
    (sites : ∀ r, Supported r forms)
    (start : ∀ {r k n ed}, FreshVisits → Scheduled r k n →
      r.world.elfController = Built.image ed → SlotTransportFor forms →
      Supported r forms → InitialSend r k n ed)
    (transfer : ∀ {r k n ed}, Scheduled r k n → SlotTransportFor forms →
      Supported r forms → TransferVisits r k n ed)
    (dispatch : ControllerDispatch) : ControllerEmissions := by
  intro r k n ed kernel first covered view elf
  have trace : Scheduled r k n := ⟨kernel,first,covered,view⟩
  have supported := sites r
  exact emits trace (start fresh trace elf transport supported)
    (dispatch trace transport supported (transfer trace transport supported))

end JobChannel.HTTPS.Agent.ProcessCore
