import Harness.Proofs.ProcessSlotRegAlu

set_option autoImplicit false

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open JobChannel.Startup

inductive RegSbb : List UInt8 → Prop where
  | sbb_r32_imm8 (modrm : UInt8) (imm : BitVec 8) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 3) :
      RegSbb (0x83 :: modrm :: immBytes 8 imm)
  | sbb_r32_imm8_rex (rex modrm : UInt8) (imm : BitVec 8) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 3) :
      RegSbb (rex :: 0x83 :: modrm :: immBytes 8 imm)
  | sbb_r64_imm8 (rex modrm : UInt8) (imm : BitVec 8) (hrex : RexWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 3) :
      RegSbb (rex :: 0x83 :: modrm :: immBytes 8 imm)
  | sbb_r32_r32 (modrm : UInt8) (hmod : modrmMod modrm = 3) :
      RegSbb [0x19, modrm]
  | sbb_r32_r32_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) :
      RegSbb [rex, 0x19, modrm]
  | sbb_r64_r64 (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) :
      RegSbb [rex, 0x19, modrm]

def regSbbForm {home : Window.Home} {live : Window.Present} (_guest _phys : Bindings)
    (known : Nat → Bool) (_s : Virtual.Cpu home live) (bytes : List UInt8) (next : Nat → Bool) :
    Prop :=
  known 0 = true ∧ RegSbb bytes ∧ ∀ i, Tracked next i → regAluFlags false known i = true

def RegSbbTransport : Prop := SlotTransportFor regSbbForm

end Harness.Proofs.ProcessSlotTransport
