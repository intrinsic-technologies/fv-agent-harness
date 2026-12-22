import Harness.Proofs.ProcessSlotCore

set_option autoImplicit false

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual

def ExtendStep {home : Window.Home} {live : Window.Present} [Bindings]
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (p : Fin 16) (s t : Virtual.Cpu home live) (known : Nat → Bool)
    (am : AddrMode) (n len : Nat) (bytes : List UInt8) : Prop :=
  Kernel.Spec.Guarantees.Booted pin w e b →
  CoveredPrefix e sig b (j+1) →
  User (traceWith e sig b) j p →
  UserStep e sig (traceWith e sig b) p j →
  ((steppedWith e sig b j).cpu.Current_Event = .No_Event ∨
    (steppedWith e sig b j).cpu.Current_Event = .Interrupt_Event) →
  ExecClear (traceWith e sig b j).cpu →
  (traceWith e sig b j).cpu.CR3 = c6iMetalLayout.slotPml4 p →
  WindowMapped live p (traceWith e sig b j).cpu.external →
  Harness.Spec.Controller.SlotReadyToStep s →
  Agree p known s (traceWith e sig b j) →
  CodeAt s bytes →
  DataLoadPre s.RIP (fun s' => am.addr s' (offsetBy s.RIP len)) n s →
  stepTo s t →
  User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
  (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
  WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
  Agree p known t (traceWith e sig b (j+1))

def ExtendPlain (op : UInt8) (n : Nat) : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (reg : BitVec 3) (am : AddrMode), am.Valid → am.rexX = 0 → am.rexB = 0 →
    @ExtendStep home live guest w e sig b j p s t known am n (3 + am.tail.length)
      (0x0F :: op :: am.modrm reg :: am.tail)

def ExtendRex (op : UInt8) (n : Nat) : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (rex : UInt8), RexNoWPrefix rex.toBitVec → ∀ (reg : BitVec 3) (am : AddrMode),
    am.Valid → rexX rex.toBitVec = am.rexX → rexB rex.toBitVec = am.rexB →
    @ExtendStep home live guest w e sig b j p s t known am n (4 + am.tail.length)
      (rex :: 0x0F :: op :: am.modrm reg :: am.tail)

def ExtendDword : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (rex : UInt8), RexWPrefix rex.toBitVec → ∀ (reg : BitVec 3) (am : AddrMode),
    am.Valid → rexX rex.toBitVec = am.rexX → rexB rex.toBitVec = am.rexB →
    @ExtendStep home live guest w e sig b j p s t known am 4 (3 + am.tail.length)
      (rex :: 0x63 :: am.modrm reg :: am.tail)

structure ExtendSteps : Prop where
  movzx_r32_m8 : ExtendPlain 0xB6 1
  movzx_r32_m8_rex : ExtendRex 0xB6 1
  movzx_r32_m16 : ExtendPlain 0xB7 2
  movzx_r32_m16_rex : ExtendRex 0xB7 2
  movsx_r32_m8 : ExtendPlain 0xBE 1
  movsx_r32_m8_rex : ExtendRex 0xBE 1
  movsxd_r64_m32 : ExtendDword

inductive ExtendEncoding (reg : BitVec 3) (am : AddrMode) : Nat → List UInt8 → Prop where
  | plain (op : UInt8) (n : Nat)
      (kind : (op = 0xB6 ∧ n = 1) ∨ (op = 0xB7 ∧ n = 2) ∨ (op = 0xBE ∧ n = 1))
      (hx : am.rexX = 0) (hb : am.rexB = 0) :
      ExtendEncoding reg am n (0x0F :: op :: am.modrm reg :: am.tail)
  | rex (op : UInt8) (n : Nat)
      (kind : (op = 0xB6 ∧ n = 1) ∨ (op = 0xB7 ∧ n = 2) ∨ (op = 0xBE ∧ n = 1))
      (rex : UInt8) (hr : RexNoWPrefix rex.toBitVec)
      (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
      ExtendEncoding reg am n (rex :: 0x0F :: op :: am.modrm reg :: am.tail)
  | dword (rex : UInt8) (hr : RexWPrefix rex.toBitVec)
      (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
      ExtendEncoding reg am 4 (rex :: 0x63 :: am.modrm reg :: am.tail)

def extendForm {home : Window.Home} {live : Window.Present} (_guest _phys : Bindings)
    (known : Nat → Bool) (s : Virtual.Cpu home live) (bytes : List UInt8)
    (next : Nat → Bool) : Prop :=
  (∀ i, next i = true → known i = true) ∧
  ∃ (reg : BitVec 3) (am : AddrMode) (n : Nat), am.Valid ∧ ExtendEncoding reg am n bytes ∧
    Window.Span live (am.addr s (offsetBy s.RIP bytes.length)).toNat n

def ExtendTransport : Prop := SlotTransportFor extendForm

end Harness.Proofs.ProcessSlotTransport
