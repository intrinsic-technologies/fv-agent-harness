import Harness.Proofs.ProcessSlotCore
import Kernel.Proofs.WriteAluSpec
import X86Proofs.Program.ReadWrite.Rmw

set_option autoImplicit false

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin)
open Kernel.Proofs.Direct.UserStepBus (WriteAlu)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

def writeAluAfter (op : WriteAlu) (known : Nat → Bool) (i : Nat) : Bool :=
  if i = 10 then known i
  else match op with
    | .inc => if i = 0 then known i else true
    | _ => true

def WriteAluStep : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (op : WriteAlu) (rex : UInt8), RexWPrefix rex.toBitVec → ∀ (am : AddrMode),
    am.Valid → rexX rex.toBitVec = am.rexX → rexB rex.toBitVec = am.rexB →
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
    CodeAt s (op.bytes rex am) →
    DataRmwPre s.RIP (fun u => am.addr u (offsetBy s.RIP (3 + am.tail.length))) 8 s →
    stepTo s t →
    User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p (writeAluAfter op known) t (traceWith e sig b (j+1))

def writeAluForm {home : Window.Home} {live : Window.Present} (guest _phys : Bindings)
    (known : Nat → Bool) (s : Virtual.Cpu home live) (bytes : List UInt8)
    (next : Nat → Bool) : Prop :=
  letI : Bindings := guest
  ∃ (op : WriteAlu) (rex : UInt8) (am : AddrMode),
    RexWPrefix rex.toBitVec ∧ am.Valid ∧ rexX rex.toBitVec = am.rexX ∧
    rexB rex.toBitVec = am.rexB ∧ bytes = op.bytes rex am ∧
    DataRmwPre s.RIP (fun u => am.addr u (offsetBy s.RIP (3 + am.tail.length))) 8 s ∧
    (∀ i, next i = true → writeAluAfter op known i = true)

def WriteAluTransport : Prop := SlotTransportFor writeAluForm

end Harness.Proofs.ProcessSlotTransport
