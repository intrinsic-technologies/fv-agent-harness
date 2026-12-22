import Harness.Proofs.ProcessToolsCondition
import Kernel.Proofs.ProcessFetchReady

set_option autoImplicit false
namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual

abbrev JumpStep {home : Window.Home} {live : Window.Present} [guest : Bindings]
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (p : Fin 16) (s t : Virtual.Cpu home live) (known : Nat → Bool)
    (bytes : List UInt8) : Prop :=
  Kernel.Spec.Guarantees.Booted pin w e b →
  CoveredPrefix e sig b (j+1) →
  User (traceWith e sig b) j p →
  UserStep e sig (traceWith e sig b) p j →
  ((steppedWith e sig b j).cpu.Current_Event = .No_Event ∨
    (steppedWith e sig b j).cpu.Current_Event = .Interrupt_Event) →
  ExecClear (traceWith e sig b j).cpu →
  WindowMapped live p (traceWith e sig b j).cpu.external →
  Harness.Spec.Controller.SlotReadyToStep s →
  Agree p known s (traceWith e sig b j) →
  CodeAt s bytes → Kernel.Spec.Machine.stepTo s t →
  User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p known t (traceWith e sig b (j+1))

abbrev JccRel8Step : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (cc : BitVec 4) (disp : BitVec 8), KnownCondition known cc →
    (condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = true →
      (branchTarget s.RIP 2 (disp.signExtend 64)).toNat < Virtual.ceiling) →
    JumpStep (guest := guest) w e sig b j p s t known (jccOpcode8 cc :: immBytes 8 disp)

abbrev JccRel32Step : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (cc : BitVec 4) (disp : BitVec 32), KnownCondition known cc →
    (condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = true →
      (branchTarget s.RIP 6 (disp.signExtend 64)).toNat < Virtual.ceiling) →
    JumpStep (guest := guest) w e sig b j p s t known (0x0F :: jccOpcode32 cc :: immBytes 32 disp)

abbrev JmpRel8Step : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (disp : BitVec 8), (branchTarget s.RIP 2 (disp.signExtend 64)).toNat < Virtual.ceiling →
    JumpStep (guest := guest) w e sig b j p s t known (0xEB :: immBytes 8 disp)

abbrev JmpRel32Step : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (disp : BitVec 32), (branchTarget s.RIP 5 (disp.signExtend 64)).toNat < Virtual.ceiling →
    JumpStep (guest := guest) w e sig b j p s t known (0xE9 :: immBytes 32 disp)

inductive JumpEncoding {home : Window.Home} {live : Window.Present}
    (known : Nat → Bool) (s : Virtual.Cpu home live) : List UInt8 → Prop where
  | jcc8 (cc : BitVec 4) (disp : BitVec 8) (reads : KnownCondition known cc)
      (target : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = true →
        (branchTarget s.RIP 2 (disp.signExtend 64)).toNat < Virtual.ceiling) :
      JumpEncoding known s (jccOpcode8 cc :: immBytes 8 disp)
  | jcc32 (cc : BitVec 4) (disp : BitVec 32) (reads : KnownCondition known cc)
      (target : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = true →
        (branchTarget s.RIP 6 (disp.signExtend 64)).toNat < Virtual.ceiling) :
      JumpEncoding known s (0x0F :: jccOpcode32 cc :: immBytes 32 disp)
  | jmp8 (disp : BitVec 8)
      (target : (branchTarget s.RIP 2 (disp.signExtend 64)).toNat < Virtual.ceiling) :
      JumpEncoding known s (0xEB :: immBytes 8 disp)
  | jmp32 (disp : BitVec 32)
      (target : (branchTarget s.RIP 5 (disp.signExtend 64)).toNat < Virtual.ceiling) :
      JumpEncoding known s (0xE9 :: immBytes 32 disp)

def jumpForm {home : Window.Home} {live : Window.Present} (_guest _phys : Bindings)
    (known : Nat → Bool) (s : Virtual.Cpu home live) (bytes : List UInt8) (next : Nat → Bool) :
    Prop :=
  JumpEncoding known s bytes ∧ ∀ i, next i = true → known i = true

abbrev JumpTransport : Prop := SlotTransportFor jumpForm

end Harness.Proofs.ProcessSlotTransport
