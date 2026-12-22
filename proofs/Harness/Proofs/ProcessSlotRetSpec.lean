import Harness.Proofs.ProcessSlotCore
import Harness.Proofs.Virtual.Data
import X86Proofs.Instructions.Call.Triple

set_option autoImplicit false
namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual

def RetStep : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool},
    Kernel.Spec.Guarantees.Booted pin w e b →
    CoveredPrefix e sig b (j+1) →
    User (traceWith e sig b) j p →
    UserStep e sig (traceWith e sig b) p j →
    ((steppedWith e sig b j).cpu.Current_Event = .No_Event ∨
      (steppedWith e sig b j).cpu.Current_Event = .Interrupt_Event) →
    ExecClear (traceWith e sig b j).cpu →
    (traceWith e sig b j).cpu.CR3 = c6iMetalLayout.slotPml4 p →
    WindowMapped live p (traceWith e sig b j).cpu.external →
    @Harness.Spec.Controller.SlotReadyToStep guest _ _ s →
    Agree p known s (traceWith e sig b j) →
    CodeAt s [0xC3] → DataRetPre s.RIP s → stepTo s t →
    User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p (after known (retEffect s)) t (traceWith e sig b (j+1))

def retForm {home : Window.Home} {live : Window.Present} (guest _phys : Bindings)
    (known : Nat → Bool) (s : Virtual.Cpu home live) (bytes : List UInt8) (next : Nat → Bool) :
    Prop :=
  letI := guest
  bytes = [0xC3] ∧ DataRetPre s.RIP s ∧ next = known

def RetTransport : Prop := SlotTransportFor retForm

end Harness.Proofs.ProcessSlotTransport
