import Harness.Proofs.ProcessSlotForm
import X86Proofs.Core.Shift
import X86Proofs.Step.FetchImm
import X86Proofs.Step.Decode
import X86Proofs.Step.Prefix
import X86Proofs.Program.Compose

set_option autoImplicit false

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

def logicKnown (known : Nat → Bool) (i : Nat) : Bool :=
  if i = 10 then known i else decide (i ∈ [0, 2, 6, 7, 11])

def shiftKnown (known : Nat → Bool) (c i : Nat) : Bool :=
  if c = 0 ∨ i = 10 then known i else
    if i = 11 then decide (c = 1) else decide (i ∈ [0, 2, 6, 7])

def rolKnown (known : Nat → Bool) (c i : Nat) : Bool :=
  if c = 0 then known i else
    if i = 0 then true else if i = 11 then decide (c = 1) else known i

def btKnown (known : Nat → Bool) (i : Nat) : Bool :=
  if i = 0 then true else if i = 6 ∨ i = 10 then known i else false

inductive RegLogicEncoding {home : Window.Home} {live : Window.Present}
    (known : Nat → Bool) (s : Virtual.Cpu home live) : List UInt8 → (Nat → Bool) → Prop where
  | and_al_imm8 (imm : BitVec 8) :
      RegLogicEncoding known s (0x24 :: immBytes 8 imm) (logicKnown known)
  | and_eax_imm32 (imm : BitVec 32) :
      RegLogicEncoding known s (0x25 :: immBytes 32 imm) (logicKnown known)
  | and_r32_imm32 (modrm : UInt8) (imm : BitVec 32) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 4) :
      RegLogicEncoding known s (0x81 :: modrm :: immBytes 32 imm) (logicKnown known)
  | and_r32_imm32_rex (rex modrm : UInt8) (imm : BitVec 32) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 4) :
      RegLogicEncoding known s (rex :: 0x81 :: modrm :: immBytes 32 imm) (logicKnown known)
  | and_r32_imm8 (modrm : UInt8) (imm : BitVec 8) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 4) :
      RegLogicEncoding known s (0x83 :: modrm :: immBytes 8 imm) (logicKnown known)
  | and_r32_imm8_rex (rex modrm : UInt8) (imm : BitVec 8) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 4) :
      RegLogicEncoding known s (rex :: 0x83 :: modrm :: immBytes 8 imm) (logicKnown known)
  | and_r32_r32 (modrm : UInt8) (hmod : modrmMod modrm = 3) :
      RegLogicEncoding known s [0x21, modrm] (logicKnown known)
  | and_r32_r32_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) :
      RegLogicEncoding known s [rex, 0x21, modrm] (logicKnown known)
  | and_r64_imm32 (rex modrm : UInt8) (imm : BitVec 32) (hrex : RexWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 4) :
      RegLogicEncoding known s (rex :: 0x81 :: modrm :: immBytes 32 imm) (logicKnown known)
  | and_r64_imm8 (rex modrm : UInt8) (imm : BitVec 8) (hrex : RexWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 4) :
      RegLogicEncoding known s (rex :: 0x83 :: modrm :: immBytes 8 imm) (logicKnown known)
  | and_r64_r64 (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) :
      RegLogicEncoding known s [rex, 0x21, modrm] (logicKnown known)
  | and_r8_imm8 (modrm : UInt8) (imm : BitVec 8) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 4) (hrm8 : (modrmRm modrm).toNat < 4) :
      RegLogicEncoding known s (0x80 :: modrm :: immBytes 8 imm) (logicKnown known)
  | and_r8_imm8_rex (rex modrm : UInt8) (imm : BitVec 8) (hrex : RexPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 4) :
      RegLogicEncoding known s (rex :: 0x80 :: modrm :: immBytes 8 imm) (logicKnown known)
  | and_r8_r8 (modrm : UInt8) (hmod : modrmMod modrm = 3) (hreg8 : (modrmReg modrm).toNat < 4)
      (hrm8 : (modrmRm modrm).toNat < 4) :
      RegLogicEncoding known s [0x20, modrm] (logicKnown known)
  | and_r8_r8_rex (rex modrm : UInt8) (hrex : RexPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) :
      RegLogicEncoding known s [rex, 0x20, modrm] (logicKnown known)
  | and_rax_imm32 (rex : UInt8) (imm : BitVec 32) (hrex : RexWPrefix rex.toBitVec) :
      RegLogicEncoding known s (rex :: 0x25 :: immBytes 32 imm) (logicKnown known)
  | bswap_r32 (op : UInt8) (hop : op ∈ [0xC8, 0xC9, 0xCA, 0xCB, 0xCC, 0xCD, 0xCE, 0xCF]) :
      RegLogicEncoding known s [0x0F, op] known
  | bswap_r32_rex (rex : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (op : UInt8)
      (hop : op ∈ [0xC8, 0xC9, 0xCA, 0xCB, 0xCC, 0xCD, 0xCE, 0xCF]) :
      RegLogicEncoding known s [rex, 0x0F, op] known
  | bt_r32_r32 (modrm : UInt8) (hmod : modrmMod modrm = 3) :
      RegLogicEncoding known s ([0x0F, 0xA3, modrm]) (btKnown known)
  | bt_r64_r64 (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (modrm : UInt8)
      (hmod : modrmMod modrm = 3) :
      RegLogicEncoding known s ([rex, 0x0F, 0xA3, modrm]) (btKnown known)
  | bts_r32_r32_rex (rex : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (modrm : UInt8)
      (hmod : modrmMod modrm = 3) :
      RegLogicEncoding known s ([rex, 0x0F, 0xAB, modrm]) (btKnown known)
  | not_r32 (modrm : UInt8) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 2) :
      RegLogicEncoding known s [0xF7, modrm] known
  | not_r32_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 2) :
      RegLogicEncoding known s [rex, 0xF7, modrm] known
  | not_r64 (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 2) :
      RegLogicEncoding known s [rex, 0xF7, modrm] known
  | or_al_imm8 (imm : BitVec 8) :
      RegLogicEncoding known s (0x0C :: immBytes 8 imm) (logicKnown known)
  | or_eax_imm32 (imm : BitVec 32) :
      RegLogicEncoding known s (0x0D :: immBytes 32 imm) (logicKnown known)
  | or_r16_r16 (modrm : UInt8) (hmod : modrmMod modrm = 3) :
      RegLogicEncoding known s [0x66, 0x09, modrm] (logicKnown known)
  | or_r32_imm32 (modrm : UInt8) (imm : BitVec 32) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 1) :
      RegLogicEncoding known s (0x81 :: modrm :: immBytes 32 imm) (logicKnown known)
  | or_r32_imm32_rex (rex modrm : UInt8) (imm : BitVec 32) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 1) :
      RegLogicEncoding known s (rex :: 0x81 :: modrm :: immBytes 32 imm) (logicKnown known)
  | or_r32_imm8 (modrm : UInt8) (imm : BitVec 8) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 1) :
      RegLogicEncoding known s (0x83 :: modrm :: immBytes 8 imm) (logicKnown known)
  | or_r32_imm8_rex (rex modrm : UInt8) (imm : BitVec 8) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 1) :
      RegLogicEncoding known s (rex :: 0x83 :: modrm :: immBytes 8 imm) (logicKnown known)
  | or_r32_r32 (modrm : UInt8) (hmod : modrmMod modrm = 3) :
      RegLogicEncoding known s [0x09, modrm] (logicKnown known)
  | or_r32_r32_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) :
      RegLogicEncoding known s [rex, 0x09, modrm] (logicKnown known)
  | or_r64_imm32 (rex modrm : UInt8) (imm : BitVec 32) (hrex : RexWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 1) :
      RegLogicEncoding known s (rex :: 0x81 :: modrm :: immBytes 32 imm) (logicKnown known)
  | or_r64_imm8 (rex modrm : UInt8) (imm : BitVec 8) (hrex : RexWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 1) :
      RegLogicEncoding known s (rex :: 0x83 :: modrm :: immBytes 8 imm) (logicKnown known)
  | or_r64_r64 (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) :
      RegLogicEncoding known s [rex, 0x09, modrm] (logicKnown known)
  | or_r8_imm8 (modrm : UInt8) (imm : BitVec 8) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 1) (hrm8 : (modrmRm modrm).toNat < 4) :
      RegLogicEncoding known s (0x80 :: modrm :: immBytes 8 imm) (logicKnown known)
  | or_r8_imm8_rex (rex modrm : UInt8) (imm : BitVec 8) (hrex : RexPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 1) :
      RegLogicEncoding known s (rex :: 0x80 :: modrm :: immBytes 8 imm) (logicKnown known)
  | or_r8_r8 (modrm : UInt8) (hmod : modrmMod modrm = 3) (hreg8 : (modrmReg modrm).toNat < 4)
      (hrm8 : (modrmRm modrm).toNat < 4) :
      RegLogicEncoding known s [0x08, modrm] (logicKnown known)
  | or_r8_r8_rex (rex modrm : UInt8) (hrex : RexPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) :
      RegLogicEncoding known s [rex, 0x08, modrm] (logicKnown known)
  | or_rax_imm32 (rex : UInt8) (imm : BitVec 32) (hrex : RexWPrefix rex.toBitVec) :
      RegLogicEncoding known s (rex :: 0x0D :: immBytes 32 imm) (logicKnown known)
  | rol_r16_imm8 (modrm imm : UInt8) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 0) :
      RegLogicEncoding known s [0x66, 0xC1, modrm, imm]
        (rolKnown known (shiftCount 16 imm.toBitVec))
  | rol_r16_imm8_rex (rex modrm imm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 0) :
      RegLogicEncoding known s [0x66, rex, 0xC1, modrm, imm]
        (rolKnown known (shiftCount 16 imm.toBitVec))
  | rol_r32_imm8 (modrm imm : UInt8) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 0) :
      RegLogicEncoding known s [0xC1, modrm, imm] (rolKnown known (shiftCount 32 imm.toBitVec))
  | rol_r32_imm8_rex (rex modrm imm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 0) :
      RegLogicEncoding known s [rex, 0xC1, modrm, imm]
        (rolKnown known (shiftCount 32 imm.toBitVec))
  | rol_r64_cl (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 0) :
      RegLogicEncoding known s [rex, 0xD3, modrm]
        (rolKnown known (shiftCount 64 ((Operand.reg 1 : Operand 8).read s)))
  | sar_r32_imm8 (modrm imm : UInt8) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 7) :
      RegLogicEncoding known s [0xC1, modrm, imm] (shiftKnown known (shiftCount 32 imm.toBitVec))
  | sar_r64_imm8 (rex modrm imm : UInt8) (hrex : RexWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 7) :
      RegLogicEncoding known s [rex, 0xC1, modrm, imm]
        (shiftKnown known (shiftCount 64 imm.toBitVec))
  | sar_r8_imm8_rex (rex modrm imm : UInt8) (hrex : RexPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 7) :
      RegLogicEncoding known s [rex, 0xC0, modrm, imm]
        (shiftKnown known (shiftCount 8 imm.toBitVec))
  | shl_r32_cl (modrm : UInt8) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 4) :
      RegLogicEncoding known s [0xD3, modrm]
        (shiftKnown known (shiftCount 32 ((Operand.reg 1 : Operand 8).read s)))
  | shl_r32_imm8 (modrm imm : UInt8) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 4) :
      RegLogicEncoding known s [0xC1, modrm, imm] (shiftKnown known (shiftCount 32 imm.toBitVec))
  | shl_r32_imm8_rex (rex modrm imm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 4) :
      RegLogicEncoding known s [rex, 0xC1, modrm, imm]
        (shiftKnown known (shiftCount 32 imm.toBitVec))
  | shl_r64_cl (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 4) :
      RegLogicEncoding known s [rex, 0xD3, modrm]
        (shiftKnown known (shiftCount 64 ((Operand.reg 1 : Operand 8).read s)))
  | shl_r64_imm8 (rex modrm imm : UInt8) (hrex : RexWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 4) :
      RegLogicEncoding known s [rex, 0xC1, modrm, imm]
        (shiftKnown known (shiftCount 64 imm.toBitVec))
  | shl_r8_imm8 (modrm imm : UInt8) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 4)
      (hrm8 : (modrmRm modrm).toNat < 4) :
      RegLogicEncoding known s [0xC0, modrm, imm] (shiftKnown known (shiftCount 8 imm.toBitVec))
  | shr_r32_cl (modrm : UInt8) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 5) :
      RegLogicEncoding known s [0xD3, modrm]
        (shiftKnown known (shiftCount 32 ((Operand.reg 1 : Operand 8).read s)))
  | shr_r32_imm8 (modrm imm : UInt8) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 5) :
      RegLogicEncoding known s [0xC1, modrm, imm] (shiftKnown known (shiftCount 32 imm.toBitVec))
  | shr_r32_imm8_rex (rex modrm imm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 5) :
      RegLogicEncoding known s [rex, 0xC1, modrm, imm]
        (shiftKnown known (shiftCount 32 imm.toBitVec))
  | shr_r32_one (modrm : UInt8) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 5) :
      RegLogicEncoding known s [0xD1, modrm] (shiftKnown known 1)
  | shr_r64_imm8 (rex modrm imm : UInt8) (hrex : RexWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 5) :
      RegLogicEncoding known s [rex, 0xC1, modrm, imm]
        (shiftKnown known (shiftCount 64 imm.toBitVec))
  | shr_r64_one (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 5) :
      RegLogicEncoding known s [rex, 0xD1, modrm] (shiftKnown known 1)
  | test_al_imm8 (imm : BitVec 8) :
      RegLogicEncoding known s (0xA8 :: immBytes 8 imm) (logicKnown known)
  | test_eax_imm32 (imm : BitVec 32) :
      RegLogicEncoding known s (0xA9 :: immBytes 32 imm) (logicKnown known)
  | test_r16_r16 (modrm : UInt8) (hmod : modrmMod modrm = 3) :
      RegLogicEncoding known s [0x66, 0x85, modrm] (logicKnown known)
  | test_r16_r16_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) :
      RegLogicEncoding known s [0x66, rex, 0x85, modrm] (logicKnown known)
  | test_r32_imm32 (modrm : UInt8) (imm : BitVec 32) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 0) :
      RegLogicEncoding known s (0xF7 :: modrm :: immBytes 32 imm) (logicKnown known)
  | test_r32_r32 (modrm : UInt8) (hmod : modrmMod modrm = 3) :
      RegLogicEncoding known s [0x85, modrm] (logicKnown known)
  | test_r32_r32_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) :
      RegLogicEncoding known s [rex, 0x85, modrm] (logicKnown known)
  | test_r64_imm32 (rex modrm : UInt8) (imm : BitVec 32) (hrex : RexWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 0) :
      RegLogicEncoding known s (rex :: 0xF7 :: modrm :: immBytes 32 imm) (logicKnown known)
  | test_r64_r64 (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) :
      RegLogicEncoding known s [rex, 0x85, modrm] (logicKnown known)
  | test_r8_imm8 (rex modrm : UInt8) (imm : BitVec 8) (hrex : RexPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 0) :
      RegLogicEncoding known s (rex :: 0xF6 :: modrm :: immBytes 8 imm) (logicKnown known)
  | test_r8_imm8_low (modrm : UInt8) (imm : BitVec 8) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 0) (hrm8 : (modrmRm modrm).toNat < 4) :
      RegLogicEncoding known s (0xF6 :: modrm :: immBytes 8 imm) (logicKnown known)
  | test_r8_r8 (modrm : UInt8) (hmod : modrmMod modrm = 3) (hreg8 : (modrmReg modrm).toNat < 4)
      (hrm8 : (modrmRm modrm).toNat < 4) :
      RegLogicEncoding known s [0x84, modrm] (logicKnown known)
  | test_r8_r8_rex (rex modrm : UInt8) (hrex : RexPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) :
      RegLogicEncoding known s [rex, 0x84, modrm] (logicKnown known)
  | xor_eax_imm32 (imm : BitVec 32) :
      RegLogicEncoding known s (0x35 :: immBytes 32 imm) (logicKnown known)
  | xor_r32_imm32 (modrm : UInt8) (imm : BitVec 32) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 6) :
      RegLogicEncoding known s (0x81 :: modrm :: immBytes 32 imm) (logicKnown known)
  | xor_r32_imm32_rex (rex modrm : UInt8) (imm : BitVec 32) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 6) :
      RegLogicEncoding known s (rex :: 0x81 :: modrm :: immBytes 32 imm) (logicKnown known)
  | xor_r32_imm8 (modrm : UInt8) (imm : BitVec 8) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 6) :
      RegLogicEncoding known s (0x83 :: modrm :: immBytes 8 imm) (logicKnown known)
  | xor_r32_r32 (modrm : UInt8) (hmod : modrmMod modrm = 3) :
      RegLogicEncoding known s [0x31, modrm] (logicKnown known)
  | xor_r32_r32_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) :
      RegLogicEncoding known s [rex, 0x31, modrm] (logicKnown known)
  | xor_r64_r64 (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) :
      RegLogicEncoding known s [rex, 0x31, modrm] (logicKnown known)
  | xor_r8_r8 (modrm : UInt8) (hmod : modrmMod modrm = 3) (hreg8 : (modrmReg modrm).toNat < 4)
      (hrm8 : (modrmRm modrm).toNat < 4) :
      RegLogicEncoding known s [0x30, modrm] (logicKnown known)

abbrev RegLogicSteps : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known next : Nat → Bool}
    {bytes : List UInt8},
    RegLogicEncoding known s bytes next →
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
    Agree p next t (traceWith e sig b (j+1))

def regLogicForm {home : Window.Home} {live : Window.Present} (_guest _phys : Bindings)
    (known : Nat → Bool) (s : Virtual.Cpu home live) (bytes : List UInt8) (next : Nat → Bool) :
    Prop :=
  ∃ out, RegLogicEncoding known s bytes out ∧ ∀ i, next i = true → out i = true

def RegLogicTransport : Prop := SlotTransportFor regLogicForm

end Harness.Proofs.ProcessSlotTransport
