import Harness.Proofs.ProcessSlotRegAlu

set_option autoImplicit false

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open JobChannel.Startup

inductive RegAdc : List UInt8 → Prop where
  | adc_r32_imm32_rex (rex modrm : UInt8) (imm : BitVec 32)
      (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 2) :
      RegAdc (rex :: 0x81 :: modrm :: immBytes 32 imm)

def regAdcForm {home : Window.Home} {live : Window.Present} (_guest _phys : Bindings)
    (known : Nat → Bool) (_s : Virtual.Cpu home live) (bytes : List UInt8) (next : Nat → Bool) :
    Prop :=
  known 0 = true ∧ RegAdc bytes ∧ ∀ i, Tracked next i → regAluFlags false known i = true

def RegAdcTransport : Prop := SlotTransportFor regAdcForm

end Harness.Proofs.ProcessSlotTransport
