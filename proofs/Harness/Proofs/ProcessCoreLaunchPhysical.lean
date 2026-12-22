import Harness.Proofs.ProcessCoreLaunch
import Harness.Proofs.ProcessCoreLaunchEntry

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ProcessCore
open X86.Machine Harness.Spec.Runtime
open JobChannel.Startup JobChannel.Controller
open _root_.Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Core (CPU)

variable {r : KernelRun} {k n i : Nat} {s t : CPU}
  {forms : ∀ {home : Window.Home} {live : Window.Present},
    Bindings → Bindings → (Nat → Bool) → Virtual.Cpu home live → List UInt8 → (Nat → Bool) → Prop}

theorem Position.sequence (p : Position r k n i s) (trace : Scheduled r k n)
    (transport : SlotTransportFor forms) (supported : Supported r forms)
    (steps : Compiled.Sequence s t) : Reaches r k n i t := by
  induction steps generalizing i with
  | nil => exact .inr ⟨i,⟨Nat.le_refl _,fun _ lo hi => False.elim (by omega)⟩,p⟩
  | cons step _ ih =>
    rcases p.execute trace transport supported step with done | ⟨j,idle,z⟩
    · exact .inl done
    · exact (ih z).prepend idle

theorem controllerStartup : ControllerStartup := by
  intro r k n ed forms visits trace elf transport supported
  rcases first_visit (n := n) trace.first with absent | ⟨i,hi,visit⟩
  · exact .inl ⟨Nat.zero_le _,fun j _ lt call =>
      absent j (Nat.le_of_lt lt) ⟨call.1,call.2.1⟩⟩
  obtain ⟨s,p,q,aligned,steps,send⟩ := start_checked trace.view elf (by omega) visit
  obtain ⟨idle,z⟩ := Position.first visits trace hi visit aligned
  rcases (z.sequence trace transport supported steps).prepend idle with done | ⟨j,quiet,last⟩
  · exact .inl done
  · exact .inr ⟨j,p,q,quiet,last,send⟩

end JobChannel.HTTPS.Agent.ProcessCore
