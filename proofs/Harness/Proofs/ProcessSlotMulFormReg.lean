import Kernel.Proofs.MulFormReg
import Harness.Proofs.ProcessSlotCore

set_option autoImplicit false

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.PageTable
open Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin)
open Kernel.Proofs.Direct.UserStepBus (MulRegInput)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

abbrev MulRegAt {home : Window.Home} {live : Window.Present} [guest : Bindings]
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (p : Fin 16) (s t : Virtual.Cpu home live)
    (known : Nat → Bool) (bytes : List UInt8) (E : Effect) : Prop :=
  Kernel.Spec.Guarantees.Booted pin w e b →
  CoveredPrefix e sig b (j+1) →
  User (traceWith e sig b) j p →
  UserStep e sig (traceWith e sig b) p j →
  ((steppedWith e sig b j).cpu.Current_Event = .No_Event ∨
    (steppedWith e sig b j).cpu.Current_Event = .Interrupt_Event) →
  ExecClear (traceWith e sig b j).cpu →
  WindowMapped live p (traceWith e sig b j).cpu.external →
  @Harness.Spec.Controller.SlotReadyToStep guest home live s →
  Agree p known s (traceWith e sig b j) →
  CodeAt s bytes → stepTo s t →
  User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
  (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
  WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
  Agree p (after known E) t (traceWith e sig b (j+1))

abbrev MulRegStep : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    {bytes : List UInt8} {E : Effect}, MulRegInput s bytes E →
    @MulRegAt home live guest w e sig b j p s t known bytes E

abbrev MulR64Step : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (rex modrm : UInt8) (_ : RexWPrefix rex.toBitVec)
      (_ : modrmMod modrm = 3) (_ : modrmReg modrm = 4),
    @MulRegAt home live guest w e sig b j p s t known [rex, 0xF7, modrm]
      (mulR64Effect s.RIP (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) s)

def mulRegForm {home : Window.Home} {live : Window.Present} (_guest _phys : Bindings)
    (known : Nat → Bool) (s : Virtual.Cpu home live) (bytes : List UInt8) (next : Nat → Bool) :
    Prop :=
  ∃ E, MulRegInput s bytes E ∧ next = after known E

abbrev MulRegTransport : Prop := SlotTransportFor mulRegForm

end Harness.Proofs.ProcessSlotTransport
