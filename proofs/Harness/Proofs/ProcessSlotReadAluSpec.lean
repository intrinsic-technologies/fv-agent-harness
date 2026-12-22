import Harness.Proofs.ProcessSlotCore
import X86Proofs.Instructions.Add.Generated.RM.Triple
import X86Proofs.Instructions.And.Generated.RM.Triple
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.M8R8.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.MR.Triple
import X86Proofs.Instructions.Cmp.Generated.R8M8.Triple
import X86Proofs.Instructions.Cmp.Generated.RM.Triple
import X86Proofs.Instructions.Or.Generated.R8M8.Triple
import X86Proofs.Instructions.Or.Generated.RM.Triple
import X86Proofs.Instructions.Sub.Generated.RM.Triple
import X86Proofs.Instructions.Test.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Test.Generated.MImm32.Triple

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport.ReadAlu
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual

def Step {home : Window.Home} {live : Window.Present} [guest : Bindings]
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (p : Fin 16) (s t : Virtual.Cpu home live) (known : Nat → Bool)
    (am : AddrMode) (len count : Nat) (bytes : List UInt8) (eff : Effect) : Prop :=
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
    DataLoadPre s.RIP (fun u => am.addr u (offsetBy s.RIP len)) count s →
    stepTo s t →
    User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p (after known eff) t (traceWith e sig b (j+1))

inductive Encoding {home : Window.Home} {live : Window.Present} (s : Virtual.Cpu home live) :
    AddrMode → Nat → Nat → List UInt8 → Effect → Prop where
  | cmp_m32_r32 (reg : BitVec 3) (am : AddrMode)
      (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
      Encoding s am (2 + am.tail.length) 4 (0x39 :: am.modrm reg :: am.tail)
        (cmpMREffect s.RIP (2 + am.tail.length) 32 (gprNumber 0 0 reg) am s)
  | add_r64_m64 (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
      Encoding s am (movLoadLen am) 8 (rex :: 0x03 :: am.modrm reg :: am.tail)
        (addR64M64Effect s.RIP (gprNumber 0 (rexR rex.toBitVec) reg) am s)
  | sub_r32_m32 (reg : BitVec 3) (am : AddrMode)
      (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
      Encoding s am (2 + am.tail.length) 4 (0x2B :: am.modrm reg :: am.tail)
        (subR32M32Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am s)
  | sub_r64_m64 (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
      Encoding s am (movLoadLen am) 8 (rex :: 0x2B :: am.modrm reg :: am.tail)
        (subR64M64Effect s.RIP (gprNumber 0 (rexR rex.toBitVec) reg) am s)
  | and_r32_m32 (reg : BitVec 3) (am : AddrMode)
      (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
      Encoding s am (2 + am.tail.length) 4 (0x23 :: am.modrm reg :: am.tail)
        (andR32M32Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am s)
  | add_r32_m32 (reg : BitVec 3) (am : AddrMode)
      (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
      Encoding s am (2 + am.tail.length) 4 (0x03 :: am.modrm reg :: am.tail)
        (addR32M32Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am s)
  | add_r32_m32_rex (rex : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
      Encoding s am (3 + am.tail.length) 4 (rex :: 0x03 :: am.modrm reg :: am.tail)
        (addR32M32Effect s.RIP (3 + am.tail.length) (gprNumber 0 (rexR rex.toBitVec) reg) am s)
  | and_r32_m32_rex (rex : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
      Encoding s am (3 + am.tail.length) 4 (rex :: 0x23 :: am.modrm reg :: am.tail)
        (andR32M32Effect s.RIP (3 + am.tail.length) (gprNumber 0 (rexR rex.toBitVec) reg) am s)
  | cmp_m16_imm8 (am : AddrMode)
      (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 8) :
      Encoding s am (4 + am.tail.length) 2 (0x66 :: 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm))
        (cmpMImm8Effect s.RIP (4 + am.tail.length) 16 am imm s)
  | cmp_m16_imm8_rex (rex : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (am : AddrMode)
      (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 8) :
      Encoding s am (5 + am.tail.length) 2 (0x66 :: rex :: 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm))
        (cmpMImm8Effect s.RIP (5 + am.tail.length) 16 am imm s)
  | cmp_m32_imm32 (am : AddrMode)
      (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 32) :
      Encoding s am (6 + am.tail.length) 4 (0x81 :: am.modrm 7 :: (am.tail ++ immBytes 32 imm))
        (cmpMImm32Effect s.RIP (6 + am.tail.length) 32 am imm s)
  | cmp_m32_imm8 (am : AddrMode)
      (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 8) :
      Encoding s am (3 + am.tail.length) 4 (0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm))
        (cmpMImm8Effect s.RIP (3 + am.tail.length) 32 am imm s)
  | cmp_m32_imm8_rex (rex : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (am : AddrMode)
      (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 8) :
      Encoding s am (4 + am.tail.length) 4 (rex :: 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm))
        (cmpMImm8Effect s.RIP (4 + am.tail.length) 32 am imm s)
  | cmp_m32_r32_rex (rex : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
      Encoding s am (3 + am.tail.length) 4 (rex :: 0x39 :: am.modrm reg :: am.tail)
        (cmpMREffect s.RIP (3 + am.tail.length) 32 (gprNumber 0 (rexR rex.toBitVec) reg) am s)
  | cmp_m64_imm32 (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (am : AddrMode)
      (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32) :
      Encoding s am (7 + am.tail.length) 8 (rex :: 0x81 :: am.modrm 7 :: (am.tail ++ immBytes 32 imm))
        (cmpMImm32Effect s.RIP (7 + am.tail.length) 64 am imm s)
  | cmp_m64_imm8 (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (am : AddrMode)
      (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 8) :
      Encoding s am (4 + am.tail.length) 8 (rex :: 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm))
        (cmpMImm8Effect s.RIP (4 + am.tail.length) 64 am imm s)
  | cmp_m64_r64 (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
      Encoding s am (3 + am.tail.length) 8 (rex :: 0x39 :: am.modrm reg :: am.tail)
        (cmpMREffect s.RIP (3 + am.tail.length) 64 (gprNumber 0 (rexR rex.toBitVec) reg) am s)
  | cmp_m8_imm8 (am : AddrMode)
      (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : UInt8) :
      Encoding s am (3 + am.tail.length) 1 (0x80 :: am.modrm 7 :: (am.tail ++ [imm]))
        (cmpM8Imm8Effect s.RIP (3 + am.tail.length) am imm.toBitVec s)
  | cmp_m8_imm8_rex (rex : UInt8) (hr : RexPrefix rex.toBitVec) (am : AddrMode)
      (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : UInt8) :
      Encoding s am (4 + am.tail.length) 1 (rex :: 0x80 :: am.modrm 7 :: (am.tail ++ [imm]))
        (cmpM8Imm8Effect s.RIP (4 + am.tail.length) am imm.toBitVec s)
  | cmp_m8_r8_rex (rex : UInt8) (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
      Encoding s am (3 + am.tail.length) 1 (rex :: 0x38 :: am.modrm reg :: am.tail)
        (cmpMREffect s.RIP (3 + am.tail.length) 8 (gprNumber 0 (rexR rex.toBitVec) reg) am s)
  | cmp_r16_m16 (reg : BitVec 3) (am : AddrMode)
      (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
      Encoding s am (3 + am.tail.length) 2 (0x66 :: 0x3B :: am.modrm reg :: am.tail)
        (cmpR16M16Effect s.RIP (3 + am.tail.length) (gprNumber 0 0 reg) am s)
  | cmp_r32_m32 (reg : BitVec 3) (am : AddrMode)
      (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
      Encoding s am (2 + am.tail.length) 4 (0x3B :: am.modrm reg :: am.tail)
        (cmpR32M32Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am s)
  | cmp_r32_m32_rex (rex : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
      Encoding s am (3 + am.tail.length) 4 (rex :: 0x3B :: am.modrm reg :: am.tail)
        (cmpR32M32Effect s.RIP (3 + am.tail.length) (gprNumber 0 (rexR rex.toBitVec) reg) am s)
  | cmp_r64_m64 (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
      Encoding s am (movLoadLen am) 8 (rex :: 0x3B :: am.modrm reg :: am.tail)
        (cmpR64M64Effect s.RIP (gprNumber 0 (rexR rex.toBitVec) reg) am s)
  | cmp_r8_m8 (reg : BitVec 3) (hreg : reg.toNat < 4) (am : AddrMode)
      (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
      Encoding s am (2 + am.tail.length) 1 (0x3A :: am.modrm reg :: am.tail)
        (cmpR8M8Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am s)
  | cmp_r8_m8_rex (rex : UInt8) (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
      Encoding s am (3 + am.tail.length) 1 (rex :: 0x3A :: am.modrm reg :: am.tail)
        (cmpR8M8Effect s.RIP (3 + am.tail.length) (gprNumber 0 (rexR rex.toBitVec) reg) am s)
  | or_r32_m32 (reg : BitVec 3) (am : AddrMode)
      (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
      Encoding s am (2 + am.tail.length) 4 (0x0B :: am.modrm reg :: am.tail)
        (orR32M32Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am s)
  | or_r8_m8 (reg : BitVec 3) (hreg : reg.toNat < 4) (am : AddrMode)
      (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
      Encoding s am (2 + am.tail.length) 1 (0x0A :: am.modrm reg :: am.tail)
        (orR8M8Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am s)
  | sub_r32_m32_rex (rex : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
      Encoding s am (3 + am.tail.length) 4 (rex :: 0x2B :: am.modrm reg :: am.tail)
        (subR32M32Effect s.RIP (3 + am.tail.length) (gprNumber 0 (rexR rex.toBitVec) reg) am s)
  | test_m32_imm32 (am : AddrMode)
      (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 32) :
      Encoding s am (6 + am.tail.length) 4 (0xF7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm))
        (testMImm32Effect s.RIP (6 + am.tail.length) 32 am imm s)
  | test_m8_imm8 (am : AddrMode)
      (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : UInt8) :
      Encoding s am (3 + am.tail.length) 1 (0xF6 :: am.modrm 0 :: (am.tail ++ [imm]))
        (testM8Imm8Effect s.RIP (3 + am.tail.length) am imm.toBitVec s)
  | test_m8_imm8_rex (rex : UInt8) (hr : RexPrefix rex.toBitVec) (am : AddrMode)
      (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : UInt8) :
      Encoding s am (4 + am.tail.length) 1 (rex :: 0xF6 :: am.modrm 0 :: (am.tail ++ [imm]))
        (testM8Imm8Effect s.RIP (4 + am.tail.length) am imm.toBitVec s)

def Form {home : Window.Home} {live : Window.Present} (guest _phys : Bindings)
    (known : Nat → Bool) (s : Virtual.Cpu home live) (bytes : List UInt8)
    (next : Nat → Bool) : Prop :=
  letI := guest
  ∃ am len count eff, Encoding s am len count bytes eff ∧
    DataLoadPre s.RIP (fun u => am.addr u (offsetBy s.RIP len)) count s ∧
    ∀ i, next i = true → after known eff i = true

def Transport : Prop := SlotTransportFor Form

def CmpM32R32 : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (reg : BitVec 3) (am : AddrMode)
      (_hv : am.Valid) (_hx : am.rexX = 0) (_hb : am.rexB = 0),
    Step (guest := guest) w e sig b j p s t known am (2 + am.tail.length) 4
      (0x39 :: am.modrm reg :: am.tail)
      (cmpMREffect s.RIP (2 + am.tail.length) 32 (gprNumber 0 0 reg) am s)

def AddR64M64 : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (rex : UInt8) (_hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (_hv : am.Valid) (_hx : rexX rex.toBitVec = am.rexX) (_hb : rexB rex.toBitVec = am.rexB),
    Step (guest := guest) w e sig b j p s t known am (movLoadLen am) 8
      (rex :: 0x03 :: am.modrm reg :: am.tail)
      (addR64M64Effect s.RIP (gprNumber 0 (rexR rex.toBitVec) reg) am s)

def SubR32M32 : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (reg : BitVec 3) (am : AddrMode)
      (_hv : am.Valid) (_hx : am.rexX = 0) (_hb : am.rexB = 0),
    Step (guest := guest) w e sig b j p s t known am (2 + am.tail.length) 4
      (0x2B :: am.modrm reg :: am.tail)
      (subR32M32Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am s)

def SubR64M64 : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (rex : UInt8) (_hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (_hv : am.Valid) (_hx : rexX rex.toBitVec = am.rexX) (_hb : rexB rex.toBitVec = am.rexB),
    Step (guest := guest) w e sig b j p s t known am (movLoadLen am) 8
      (rex :: 0x2B :: am.modrm reg :: am.tail)
      (subR64M64Effect s.RIP (gprNumber 0 (rexR rex.toBitVec) reg) am s)

def AndR32M32 : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (reg : BitVec 3) (am : AddrMode)
      (_hv : am.Valid) (_hx : am.rexX = 0) (_hb : am.rexB = 0),
    Step (guest := guest) w e sig b j p s t known am (2 + am.tail.length) 4
      (0x23 :: am.modrm reg :: am.tail)
      (andR32M32Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am s)

def AddR32M32 : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (reg : BitVec 3) (am : AddrMode)
      (_hv : am.Valid) (_hx : am.rexX = 0) (_hb : am.rexB = 0),
    Step (guest := guest) w e sig b j p s t known am (2 + am.tail.length) 4
      (0x03 :: am.modrm reg :: am.tail)
      (addR32M32Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am s)

def AddR32M32Rex : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (rex : UInt8) (_hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (_hv : am.Valid) (_hx : rexX rex.toBitVec = am.rexX) (_hb : rexB rex.toBitVec = am.rexB),
    Step (guest := guest) w e sig b j p s t known am (3 + am.tail.length) 4
      (rex :: 0x03 :: am.modrm reg :: am.tail)
      (addR32M32Effect s.RIP (3 + am.tail.length) (gprNumber 0 (rexR rex.toBitVec) reg) am s)

def AndR32M32Rex : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (rex : UInt8) (_hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (_hv : am.Valid) (_hx : rexX rex.toBitVec = am.rexX) (_hb : rexB rex.toBitVec = am.rexB),
    Step (guest := guest) w e sig b j p s t known am (3 + am.tail.length) 4
      (rex :: 0x23 :: am.modrm reg :: am.tail)
      (andR32M32Effect s.RIP (3 + am.tail.length) (gprNumber 0 (rexR rex.toBitVec) reg) am s)

def CmpM16Imm8 : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (am : AddrMode)
      (_hv : am.Valid) (_hx : am.rexX = 0) (_hb : am.rexB = 0) (imm : BitVec 8),
    Step (guest := guest) w e sig b j p s t known am (4 + am.tail.length) 2
      (0x66 :: 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm))
      (cmpMImm8Effect s.RIP (4 + am.tail.length) 16 am imm s)

def CmpM16Imm8Rex : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (rex : UInt8) (_hrex : RexNoWPrefix rex.toBitVec) (am : AddrMode)
      (_hv : am.Valid) (_hx : rexX rex.toBitVec = am.rexX) (_hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 8),
    Step (guest := guest) w e sig b j p s t known am (5 + am.tail.length) 2
      (0x66 :: rex :: 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm))
      (cmpMImm8Effect s.RIP (5 + am.tail.length) 16 am imm s)

def CmpM32Imm32 : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (am : AddrMode)
      (_hv : am.Valid) (_hx : am.rexX = 0) (_hb : am.rexB = 0) (imm : BitVec 32),
    Step (guest := guest) w e sig b j p s t known am (6 + am.tail.length) 4
      (0x81 :: am.modrm 7 :: (am.tail ++ immBytes 32 imm))
      (cmpMImm32Effect s.RIP (6 + am.tail.length) 32 am imm s)

def CmpM32Imm8 : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (am : AddrMode)
      (_hv : am.Valid) (_hx : am.rexX = 0) (_hb : am.rexB = 0) (imm : BitVec 8),
    Step (guest := guest) w e sig b j p s t known am (3 + am.tail.length) 4
      (0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm))
      (cmpMImm8Effect s.RIP (3 + am.tail.length) 32 am imm s)

def CmpM32Imm8Rex : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (rex : UInt8) (_hrex : RexNoWPrefix rex.toBitVec) (am : AddrMode)
      (_hv : am.Valid) (_hx : rexX rex.toBitVec = am.rexX) (_hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 8),
    Step (guest := guest) w e sig b j p s t known am (4 + am.tail.length) 4
      (rex :: 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm))
      (cmpMImm8Effect s.RIP (4 + am.tail.length) 32 am imm s)

def CmpM32R32Rex : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (rex : UInt8) (_hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (_hv : am.Valid) (_hx : rexX rex.toBitVec = am.rexX) (_hb : rexB rex.toBitVec = am.rexB),
    Step (guest := guest) w e sig b j p s t known am (3 + am.tail.length) 4
      (rex :: 0x39 :: am.modrm reg :: am.tail)
      (cmpMREffect s.RIP (3 + am.tail.length) 32 (gprNumber 0 (rexR rex.toBitVec) reg) am s)

def CmpM64Imm32 : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (rex : UInt8) (_hrex : RexWPrefix rex.toBitVec) (am : AddrMode)
      (_hv : am.Valid) (_hx : rexX rex.toBitVec = am.rexX) (_hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32),
    Step (guest := guest) w e sig b j p s t known am (7 + am.tail.length) 8
      (rex :: 0x81 :: am.modrm 7 :: (am.tail ++ immBytes 32 imm))
      (cmpMImm32Effect s.RIP (7 + am.tail.length) 64 am imm s)

def CmpM64Imm8 : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (rex : UInt8) (_hrex : RexWPrefix rex.toBitVec) (am : AddrMode)
      (_hv : am.Valid) (_hx : rexX rex.toBitVec = am.rexX) (_hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 8),
    Step (guest := guest) w e sig b j p s t known am (4 + am.tail.length) 8
      (rex :: 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm))
      (cmpMImm8Effect s.RIP (4 + am.tail.length) 64 am imm s)

def CmpM64R64 : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (rex : UInt8) (_hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (_hv : am.Valid) (_hx : rexX rex.toBitVec = am.rexX) (_hb : rexB rex.toBitVec = am.rexB),
    Step (guest := guest) w e sig b j p s t known am (3 + am.tail.length) 8
      (rex :: 0x39 :: am.modrm reg :: am.tail)
      (cmpMREffect s.RIP (3 + am.tail.length) 64 (gprNumber 0 (rexR rex.toBitVec) reg) am s)

def CmpM8Imm8 : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (am : AddrMode)
      (_hv : am.Valid) (_hx : am.rexX = 0) (_hb : am.rexB = 0) (imm : UInt8),
    Step (guest := guest) w e sig b j p s t known am (3 + am.tail.length) 1
      (0x80 :: am.modrm 7 :: (am.tail ++ [imm]))
      (cmpM8Imm8Effect s.RIP (3 + am.tail.length) am imm.toBitVec s)

def CmpM8Imm8Rex : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (rex : UInt8) (_hr : RexPrefix rex.toBitVec) (am : AddrMode)
      (_hv : am.Valid) (_hx : rexX rex.toBitVec = am.rexX) (_hb : rexB rex.toBitVec = am.rexB) (imm : UInt8),
    Step (guest := guest) w e sig b j p s t known am (4 + am.tail.length) 1
      (rex :: 0x80 :: am.modrm 7 :: (am.tail ++ [imm]))
      (cmpM8Imm8Effect s.RIP (4 + am.tail.length) am imm.toBitVec s)

def CmpM8R8Rex : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (rex : UInt8) (_hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (_hv : am.Valid) (_hx : rexX rex.toBitVec = am.rexX) (_hb : rexB rex.toBitVec = am.rexB),
    Step (guest := guest) w e sig b j p s t known am (3 + am.tail.length) 1
      (rex :: 0x38 :: am.modrm reg :: am.tail)
      (cmpMREffect s.RIP (3 + am.tail.length) 8 (gprNumber 0 (rexR rex.toBitVec) reg) am s)

def CmpR16M16 : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (reg : BitVec 3) (am : AddrMode)
      (_hv : am.Valid) (_hx : am.rexX = 0) (_hb : am.rexB = 0),
    Step (guest := guest) w e sig b j p s t known am (3 + am.tail.length) 2
      (0x66 :: 0x3B :: am.modrm reg :: am.tail)
      (cmpR16M16Effect s.RIP (3 + am.tail.length) (gprNumber 0 0 reg) am s)

def CmpR32M32 : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (reg : BitVec 3) (am : AddrMode)
      (_hv : am.Valid) (_hx : am.rexX = 0) (_hb : am.rexB = 0),
    Step (guest := guest) w e sig b j p s t known am (2 + am.tail.length) 4
      (0x3B :: am.modrm reg :: am.tail)
      (cmpR32M32Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am s)

def CmpR32M32Rex : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (rex : UInt8) (_hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (_hv : am.Valid) (_hx : rexX rex.toBitVec = am.rexX) (_hb : rexB rex.toBitVec = am.rexB),
    Step (guest := guest) w e sig b j p s t known am (3 + am.tail.length) 4
      (rex :: 0x3B :: am.modrm reg :: am.tail)
      (cmpR32M32Effect s.RIP (3 + am.tail.length) (gprNumber 0 (rexR rex.toBitVec) reg) am s)

def CmpR64M64 : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (rex : UInt8) (_hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (_hv : am.Valid) (_hx : rexX rex.toBitVec = am.rexX) (_hb : rexB rex.toBitVec = am.rexB),
    Step (guest := guest) w e sig b j p s t known am (movLoadLen am) 8
      (rex :: 0x3B :: am.modrm reg :: am.tail)
      (cmpR64M64Effect s.RIP (gprNumber 0 (rexR rex.toBitVec) reg) am s)

def CmpR8M8 : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (reg : BitVec 3) (_hreg : reg.toNat < 4) (am : AddrMode)
      (_hv : am.Valid) (_hx : am.rexX = 0) (_hb : am.rexB = 0),
    Step (guest := guest) w e sig b j p s t known am (2 + am.tail.length) 1
      (0x3A :: am.modrm reg :: am.tail)
      (cmpR8M8Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am s)

def CmpR8M8Rex : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (rex : UInt8) (_hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (_hv : am.Valid) (_hx : rexX rex.toBitVec = am.rexX) (_hb : rexB rex.toBitVec = am.rexB),
    Step (guest := guest) w e sig b j p s t known am (3 + am.tail.length) 1
      (rex :: 0x3A :: am.modrm reg :: am.tail)
      (cmpR8M8Effect s.RIP (3 + am.tail.length) (gprNumber 0 (rexR rex.toBitVec) reg) am s)

def OrR32M32 : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (reg : BitVec 3) (am : AddrMode)
      (_hv : am.Valid) (_hx : am.rexX = 0) (_hb : am.rexB = 0),
    Step (guest := guest) w e sig b j p s t known am (2 + am.tail.length) 4
      (0x0B :: am.modrm reg :: am.tail)
      (orR32M32Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am s)

def OrR8M8 : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (reg : BitVec 3) (_hreg : reg.toNat < 4) (am : AddrMode)
      (_hv : am.Valid) (_hx : am.rexX = 0) (_hb : am.rexB = 0),
    Step (guest := guest) w e sig b j p s t known am (2 + am.tail.length) 1
      (0x0A :: am.modrm reg :: am.tail)
      (orR8M8Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am s)

def SubR32M32Rex : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (rex : UInt8) (_hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (_hv : am.Valid) (_hx : rexX rex.toBitVec = am.rexX) (_hb : rexB rex.toBitVec = am.rexB),
    Step (guest := guest) w e sig b j p s t known am (3 + am.tail.length) 4
      (rex :: 0x2B :: am.modrm reg :: am.tail)
      (subR32M32Effect s.RIP (3 + am.tail.length) (gprNumber 0 (rexR rex.toBitVec) reg) am s)

def TestM32Imm32 : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (am : AddrMode)
      (_hv : am.Valid) (_hx : am.rexX = 0) (_hb : am.rexB = 0) (imm : BitVec 32),
    Step (guest := guest) w e sig b j p s t known am (6 + am.tail.length) 4
      (0xF7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm))
      (testMImm32Effect s.RIP (6 + am.tail.length) 32 am imm s)

def TestM8Imm8 : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (am : AddrMode)
      (_hv : am.Valid) (_hx : am.rexX = 0) (_hb : am.rexB = 0) (imm : UInt8),
    Step (guest := guest) w e sig b j p s t known am (3 + am.tail.length) 1
      (0xF6 :: am.modrm 0 :: (am.tail ++ [imm]))
      (testM8Imm8Effect s.RIP (3 + am.tail.length) am imm.toBitVec s)

def TestM8Imm8Rex : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (rex : UInt8) (_hr : RexPrefix rex.toBitVec) (am : AddrMode)
      (_hv : am.Valid) (_hx : rexX rex.toBitVec = am.rexX) (_hb : rexB rex.toBitVec = am.rexB) (imm : UInt8),
    Step (guest := guest) w e sig b j p s t known am (4 + am.tail.length) 1
      (rex :: 0xF6 :: am.modrm 0 :: (am.tail ++ [imm]))
      (testM8Imm8Effect s.RIP (4 + am.tail.length) am imm.toBitVec s)

end Harness.Proofs.ProcessSlotTransport.ReadAlu
