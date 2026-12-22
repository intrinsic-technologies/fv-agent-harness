import Harness.Proofs.ProcessSlotTransport
import Harness.Proofs.Virtual.Data
import Kernel.Proofs.ProcessFetchReady
import X86Proofs.Instructions.Push.Step
import X86Proofs.Instructions.Pop.Step

set_option autoImplicit false

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual

inductive StackForm {home : Window.Home} {live : Window.Present} [Bindings]
    (s : Virtual.Cpu home live) : List UInt8 → Prop
  | push (op : UInt8) (hop : PushOpcode op) (w : DataWritable s (pushAddr s) 8) :
      StackForm s [op]
  | pushRex (rex op : UInt8) (hr : RexPrefix rex.toBitVec) (hop : PushOpcode op)
      (w : DataWritable s (pushAddr s) 8) : StackForm s [rex, op]
  | pop (op : UInt8) (hop : PopOpcode op) (r : DataReadable s (stackPtr s) 8) :
      StackForm s [op]
  | popRex (rex op : UInt8) (hr : RexPrefix rex.toBitVec) (hop : PopOpcode op)
      (r : DataReadable s (stackPtr s) 8) : StackForm s [rex, op]

def StackStep : Prop :=
  ∀ [guest : Bindings] {home : Window.Home} {live : Window.Present}
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live}
    {known : Nat → Bool} {bytes : List UInt8},
    StackForm s bytes →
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
    CodeAt s bytes → stepTo s t →
    User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p known t (traceWith e sig b (j+1))

def stackForm {home : Window.Home} {live : Window.Present} (guest _phys : Bindings)
    (known : Nat → Bool) (s : Virtual.Cpu home live) (bytes : List UInt8)
    (next : Nat → Bool) : Prop :=
  letI := guest
  StackForm s bytes ∧ next = known

def StackTransport : Prop := SlotTransportFor stackForm

end Harness.Proofs.ProcessSlotTransport
