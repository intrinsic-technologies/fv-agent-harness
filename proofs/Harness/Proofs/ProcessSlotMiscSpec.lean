import Harness.Proofs.ProcessSlotTransport
import Kernel.Proofs.ProcessFetchReady
import X86Proofs.Instructions.NopMem.Triple

set_option autoImplicit false

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual

inductive MiscEncoding : List UInt8 → Prop where
  | cld : MiscEncoding [0xfc]
  | nop : MiscEncoding [0x90]
  | nop66 : MiscEncoding [0x66, 0x90]
  | nopR (modrm : UInt8) (hm : modrmMod modrm = 3) (hr : modrmReg modrm = 0) :
      MiscEncoding [0x0f, 0x1f, modrm]
  | nopM (pre : List UInt8) (hp : ∀ q ∈ pre, NopPrefix q) (hl : pre.length ≤ 7)
      (am : AddrMode) (hv : am.Valid) (hb : am.rexB = 0) (hx : am.rexX = 0) :
      MiscEncoding (encodeNopM pre am)

def MiscStep (bytes : List UInt8) : Prop :=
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
    WindowMapped live p (traceWith e sig b j).cpu.external →
    @Harness.Spec.Controller.SlotReadyToStep guest _ _ s →
    Agree p known s (traceWith e sig b j) →
    CodeAt s bytes → Kernel.Spec.Machine.stepTo s t →
    User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p known t (traceWith e sig b (j+1))

abbrev CldStep : Prop := MiscStep [0xfc]

def MiscSteps : Prop := ∀ {bytes : List UInt8}, MiscEncoding bytes → MiscStep bytes

def miscForm {home : Window.Home} {live : Window.Present} (_guest _phys : Bindings)
    (known : Nat → Bool) (_s : Virtual.Cpu home live) (bytes : List UInt8)
    (next : Nat → Bool) : Prop :=
  MiscEncoding bytes ∧ ∀ i, next i = true → known i = true

abbrev MiscTransport : Prop := SlotTransportFor miscForm

end Harness.Proofs.ProcessSlotTransport
