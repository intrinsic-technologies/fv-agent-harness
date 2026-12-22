import Harness.Proofs.ProcessSlotCore
import X86Proofs.Instructions.Mov.Triple

set_option autoImplicit false

namespace Harness.Proofs.ProcessSlotTransport.RegMove
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual

inductive Bytes : List UInt8 → Prop where
  | mov_r32_r32 (modrm : UInt8) (hmod : modrmMod modrm = 3) :
      Bytes [0x89, modrm]
  | mov_r32_r32_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) : Bytes [rex, 0x89, modrm]
  | mov_r64_r64 (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) : Bytes [rex, 0x89, modrm]
  | lea_r64 (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3)
      (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
      (hb : rexB rex.toBitVec = am.rexB) : Bytes (rex :: 0x8D :: am.modrm reg :: am.tail)
  | lea_r32 (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
      (hx : am.rexX = 0) (hb : am.rexB = 0) : Bytes (0x8D :: am.modrm reg :: am.tail)
  | lea_r32_rex (rex : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3)
      (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
      (hb : rexB rex.toBitVec = am.rexB) : Bytes (rex :: 0x8D :: am.modrm reg :: am.tail)
  | mov_r32_imm32 (op : UInt8) (hop : MovImmOpcode op) (imm : BitVec 32) :
      Bytes (op :: immBytes 32 imm)
  | mov_r32_imm32_rex (rex op : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
      (hop : MovImmOpcode op) (imm : BitVec 32) : Bytes (rex :: op :: immBytes 32 imm)
  | mov_r64_imm32 (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 0) (imm : BitVec 32) :
      Bytes (rex :: 0xC7 :: modrm :: immBytes 32 imm)
  | mov_r64_imm64 (rex op : UInt8) (hrex : RexWPrefix rex.toBitVec)
      (hop : MovImmOpcode op) (imm : BitVec 64) : Bytes (rex :: op :: immBytes 64 imm)
  | mov_r8_r8 (modrm : UInt8) (hmod : modrmMod modrm = 3)
      (hreg : (modrmReg modrm).toNat < 4) (hrm : (modrmRm modrm).toNat < 4) :
      Bytes [0x88, modrm]
  | mov_r8_r8_rex (rex : UInt8) (hr : RexPrefix rex.toBitVec) (modrm : UInt8)
      (hmod : modrmMod modrm = 3) : Bytes [rex, 0x88, modrm]
  | mov_r16_r16 (modrm : UInt8) (hmod : modrmMod modrm = 3) :
      Bytes [0x66, 0x89, modrm]
  | mov_r16_r16_rex (rex : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (modrm : UInt8)
      (hmod : modrmMod modrm = 3) : Bytes [0x66, rex, 0x89, modrm]
  | mov_r8_imm8 (op : UInt8) (hop : op ∈ [0xB0, 0xB1, 0xB2, 0xB3]) (imm : BitVec 8) :
      Bytes (op :: immBytes 8 imm)
  | mov_r8_imm8_rex (rex : UInt8) (hr : RexPrefix rex.toBitVec) (op : UInt8)
      (hop : op ∈ [0xB0, 0xB1, 0xB2, 0xB3, 0xB4, 0xB5, 0xB6, 0xB7]) (imm : BitVec 8) :
      Bytes (rex :: op :: immBytes 8 imm)
  | mov_r16_imm16 (op : UInt8) (hop : MovImmOpcode op) (imm : BitVec 16) :
      Bytes (0x66 :: op :: immBytes 16 imm)
  | mov_r16_imm16_rex (rex : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (op : UInt8)
      (hop : MovImmOpcode op) (imm : BitVec 16) : Bytes (0x66 :: rex :: op :: immBytes 16 imm)
  | movzx_r32_r16 (modrm : UInt8) (hmod : modrmMod modrm = 3)
      : Bytes [0x0F, 0xB7, modrm]
  | movzx_r32_r16_rex (rex : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (modrm : UInt8)
      (hmod : modrmMod modrm = 3) : Bytes [rex, 0x0F, 0xB7, modrm]
  | movzx_r32_r8 (modrm : UInt8) (hmod : modrmMod modrm = 3)
      (hrm : (modrmRm modrm).toNat < 4) : Bytes [0x0F, 0xB6, modrm]
  | movzx_r32_r8_rex (rex : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (modrm : UInt8)
      (hmod : modrmMod modrm = 3) : Bytes [rex, 0x0F, 0xB6, modrm]
  | movzx_r64_r8 (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (modrm : UInt8)
      (hmod : modrmMod modrm = 3) : Bytes [rex, 0x0F, 0xB6, modrm]
  | movzx_r64_r16 (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (modrm : UInt8)
      (hmod : modrmMod modrm = 3) : Bytes [rex, 0x0F, 0xB7, modrm]
  | movzx_r16_r8 (modrm : UInt8) (hmod : modrmMod modrm = 3)
      (hrm : (modrmRm modrm).toNat < 4) : Bytes [0x66, 0x0F, 0xB6, modrm]
  | movzx_r16_r8_rex (rex : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (modrm : UInt8)
      (hmod : modrmMod modrm = 3) : Bytes [0x66, rex, 0x0F, 0xB6, modrm]
  | movsx_r32_r16 (modrm : UInt8) (hmod : modrmMod modrm = 3)
      : Bytes [0x0F, 0xBF, modrm]
  | movsx_r32_r16_rex (rex : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (modrm : UInt8)
      (hmod : modrmMod modrm = 3) : Bytes [rex, 0x0F, 0xBF, modrm]
  | movsx_r32_r8 (modrm : UInt8) (hmod : modrmMod modrm = 3)
      (hrm : (modrmRm modrm).toNat < 4) : Bytes [0x0F, 0xBE, modrm]
  | movsx_r32_r8_rex (rex : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (modrm : UInt8)
      (hmod : modrmMod modrm = 3) : Bytes [rex, 0x0F, 0xBE, modrm]
  | movsx_r64_r8 (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (modrm : UInt8)
      (hmod : modrmMod modrm = 3) : Bytes [rex, 0x0F, 0xBE, modrm]
  | movsx_r64_r16 (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (modrm : UInt8)
      (hmod : modrmMod modrm = 3) : Bytes [rex, 0x0F, 0xBF, modrm]
  | movsx_r16_r8 (modrm : UInt8) (hmod : modrmMod modrm = 3)
      (hrm : (modrmRm modrm).toNat < 4) : Bytes [0x66, 0x0F, 0xBE, modrm]
  | movsx_r16_r8_rex (rex : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (modrm : UInt8)
      (hmod : modrmMod modrm = 3) : Bytes [0x66, rex, 0x0F, 0xBE, modrm]
  | movsxd_r64_r32 (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (modrm : UInt8)
      (hmod : modrmMod modrm = 3) : Bytes [rex, 0x63, modrm]

def Step (bytes : List UInt8) : Prop :=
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
    CodeAt s bytes →
    stepTo s t →
    User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p known t (traceWith e sig b (j+1))

def Transport : Prop := ∀ {bytes}, Bytes bytes → Step bytes

def form {home : Window.Home} {live : Window.Present} (_guest _phys : Bindings)
    (known : Nat → Bool) (_s : Virtual.Cpu home live) (bytes : List UInt8) (next : Nat → Bool) :
    Prop :=
  Bytes bytes ∧ next = known

def Replay : Prop := SlotTransportFor form

def subsetForm {home : Window.Home} {live : Window.Present} (_guest _phys : Bindings)
    (known : Nat → Bool) (_s : Virtual.Cpu home live) (bytes : List UInt8) (next : Nat → Bool) :
    Prop :=
  Bytes bytes ∧ ∀ i, next i = true → known i = true

def SubsetReplay : Prop := SlotTransportFor subsetForm

end Harness.Proofs.ProcessSlotTransport.RegMove
