import Harness.Proofs.ProcessToolsCondition
import Kernel.Proofs.ProcessFetchReady
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple

set_option autoImplicit false

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual

inductive CondCode (cc : BitVec 4) : List UInt8 → Prop where
  | set8 (m : UInt8) (reg : modrmMod m = 3) (low : (modrmRm m).toNat < 4) :
      CondCode cc [0x0f, setccOpcode cc, m]
  | set8Rex (r m : UInt8) (rex : RexPrefix r.toBitVec) (reg : modrmMod m = 3) :
      CondCode cc [r, 0x0f, setccOpcode cc, m]
  | cmov32 (m : UInt8) (reg : modrmMod m = 3) :
      CondCode cc [0x0f, cmovOpcode cc, m]
  | cmov32Rex (r m : UInt8) (rex : RexNoWPrefix r.toBitVec) (reg : modrmMod m = 3) :
      CondCode cc [r, 0x0f, cmovOpcode cc, m]
  | cmov64 (r m : UInt8) (rex : RexWPrefix r.toBitVec) (reg : modrmMod m = 3) :
      CondCode cc [r, 0x0f, cmovOpcode cc, m]

def CondStep : Prop :=
  ∀ [guest : Bindings] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j : Nat} {p : Fin 16} {home : Window.Home} {live : Window.Present}
    {s t : Virtual.Cpu home live} {known : Nat → Bool} {bytes : List UInt8} (cc : BitVec 4),
    CondCode cc bytes → KnownCondition known cc →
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

def condForm {home : Window.Home} {live : Window.Present} (_guest _phys : Bindings)
    (known : Nat → Bool) (_s : Virtual.Cpu home live) (bytes : List UInt8) (next : Nat → Bool) :
    Prop :=
  ∃ cc, CondCode cc bytes ∧ KnownCondition known cc ∧ next = known

def CondTransport : Prop := SlotTransportFor condForm

end Harness.Proofs.ProcessSlotTransport
