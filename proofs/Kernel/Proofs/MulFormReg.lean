import Kernel.Proofs.UserStepBusRule
import X86Proofs.Instructions.Mul.Generated.R.Triple
import X86Proofs.Instructions.Imul.Generated.R.Triple
import X86Proofs.Instructions.Div.Generated.R.Triple
import X86Proofs.Instructions.Idiv.Generated.R.Triple
import X86Proofs.Instructions.Imul.Generated.RR.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm8.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm32.Triple

set_option autoImplicit false

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Machine X86.Helpers X86Proofs
open X86.UserProcess (codeRange)

inductive MulRegInput {σ : Type} [PhysicalMemory σ] (s : X86.State σ) : List UInt8 → X86Proofs.Effect → Prop
  | mulR64 (rex modrm : UInt8) (hr : RexWPrefix rex.toBitVec)
      (hm : modrmMod modrm = 3) (hg : modrmReg modrm = 4) :
      MulRegInput s [rex, 0xF7, modrm]
        (mulR64Effect s.RIP (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) s)
  | mulR32 (modrm : UInt8)
      (hm : modrmMod modrm = 3) (hg : modrmReg modrm = 4) :
      MulRegInput s [0xF7, modrm]
        (mulR32Effect s.RIP 2 (gprNumber 0 0 (modrmRm modrm)) s)
  | mulR32Rex (rex modrm : UInt8) (hr : RexNoWPrefix rex.toBitVec)
      (hm : modrmMod modrm = 3) (hg : modrmReg modrm = 4) :
      MulRegInput s [rex, 0xF7, modrm]
        (mulR32Effect s.RIP 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) s)
  | imulR64 (rex modrm : UInt8) (hr : RexWPrefix rex.toBitVec)
      (hm : modrmMod modrm = 3) (hg : modrmReg modrm = 5) :
      MulRegInput s [rex, 0xF7, modrm]
        (imulR64Effect s.RIP (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) s)
  | imulR32 (modrm : UInt8)
      (hm : modrmMod modrm = 3) (hg : modrmReg modrm = 5) :
      MulRegInput s [0xF7, modrm]
        (imulR32Effect s.RIP 2 (gprNumber 0 0 (modrmRm modrm)) s)
  | imulR32Rex (rex modrm : UInt8) (hr : RexNoWPrefix rex.toBitVec)
      (hm : modrmMod modrm = 3) (hg : modrmReg modrm = 5) :
      MulRegInput s [rex, 0xF7, modrm]
        (imulR32Effect s.RIP 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) s)
  | divR64 (rex modrm : UInt8) (hr : RexWPrefix rex.toBitVec)
      (hm : modrmMod modrm = 3) (hg : modrmReg modrm = 6)
      (hd : DivDefined ((Operand.reg 2 : Operand 64).read s ++ (Operand.reg 0 : Operand 64).read s)
        ((Operand.reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) : Operand 64).read s)) :
      MulRegInput s [rex, 0xF7, modrm]
        (divR64Effect s.RIP (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) s)
  | divR32 (modrm : UInt8)
      (hm : modrmMod modrm = 3) (hg : modrmReg modrm = 6)
      (hd : DivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s)
        ((Operand.reg (gprNumber 0 0 (modrmRm modrm)) : Operand 32).read s)) :
      MulRegInput s [0xF7, modrm]
        (divR32Effect s.RIP 2 (gprNumber 0 0 (modrmRm modrm)) s)
  | divR32Rex (rex modrm : UInt8) (hr : RexNoWPrefix rex.toBitVec)
      (hm : modrmMod modrm = 3) (hg : modrmReg modrm = 6)
      (hd : DivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s)
        ((Operand.reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) : Operand 32).read s)) :
      MulRegInput s [rex, 0xF7, modrm]
        (divR32Effect s.RIP 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) s)
  | idivR64 (rex modrm : UInt8) (hr : RexWPrefix rex.toBitVec)
      (hm : modrmMod modrm = 3) (hg : modrmReg modrm = 7)
      (hd : IdivDefined ((Operand.reg 2 : Operand 64).read s ++ (Operand.reg 0 : Operand 64).read s)
        ((Operand.reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) : Operand 64).read s)) :
      MulRegInput s [rex, 0xF7, modrm]
        (idivR64Effect s.RIP (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) s)
  | idivR32 (modrm : UInt8)
      (hm : modrmMod modrm = 3) (hg : modrmReg modrm = 7)
      (hd : IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s)
        ((Operand.reg (gprNumber 0 0 (modrmRm modrm)) : Operand 32).read s)) :
      MulRegInput s [0xF7, modrm]
        (idivR32Effect s.RIP 2 (gprNumber 0 0 (modrmRm modrm)) s)
  | idivR32Rex (rex modrm : UInt8) (hr : RexNoWPrefix rex.toBitVec)
      (hm : modrmMod modrm = 3) (hg : modrmReg modrm = 7)
      (hd : IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s)
        ((Operand.reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) : Operand 32).read s)) :
      MulRegInput s [rex, 0xF7, modrm]
        (idivR32Effect s.RIP 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) s)
  | imulR64R64 (rex : UInt8) (hr : RexWPrefix rex.toBitVec) (modrm : UInt8)
      (hm : modrmMod modrm = 3) :
      MulRegInput s [rex, 0x0F, 0xAF, modrm]
        (imulR64R64Effect s.RIP 4 (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
          (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) s)
  | imulR32R32 (modrm : UInt8)
      (hm : modrmMod modrm = 3) :
      MulRegInput s [0x0F, 0xAF, modrm]
        (imulR32R32Effect s.RIP 3 (gprNumber 0 0 (modrmReg modrm))
          (gprNumber 0 0 (modrmRm modrm)) s)
  | imulR32R32Rex (rex : UInt8) (hr : RexNoWPrefix rex.toBitVec) (modrm : UInt8)
      (hm : modrmMod modrm = 3) :
      MulRegInput s [rex, 0x0F, 0xAF, modrm]
        (imulR32R32Effect s.RIP 4 (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
          (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) s)
  | imulR64R64Imm8 (rex : UInt8) (hr : RexWPrefix rex.toBitVec) (modrm : UInt8)
      (hm : modrmMod modrm = 3) (imm : BitVec 8) :
      MulRegInput s (rex :: 0x6B :: modrm :: immBytes 8 imm)
        (imulR64R64Imm8Effect s.RIP 4 (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
          (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm s)
  | imulR32R32Imm8 (modrm : UInt8)
      (hm : modrmMod modrm = 3) (imm : BitVec 8) :
      MulRegInput s (0x6B :: modrm :: immBytes 8 imm)
        (imulR32R32Imm8Effect s.RIP 3 (gprNumber 0 0 (modrmReg modrm))
          (gprNumber 0 0 (modrmRm modrm)) imm s)
  | imulR32R32Imm8Rex (rex : UInt8) (hr : RexNoWPrefix rex.toBitVec) (modrm : UInt8)
      (hm : modrmMod modrm = 3) (imm : BitVec 8) :
      MulRegInput s (rex :: 0x6B :: modrm :: immBytes 8 imm)
        (imulR32R32Imm8Effect s.RIP 4 (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
          (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm s)
  | imulR64R64Imm32 (rex : UInt8) (hr : RexWPrefix rex.toBitVec) (modrm : UInt8)
      (hm : modrmMod modrm = 3) (imm : BitVec 32) :
      MulRegInput s (rex :: 0x69 :: modrm :: immBytes 32 imm)
        (imulR64R64Imm32Effect s.RIP 7 (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
          (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm s)
  | imulR32R32Imm32 (modrm : UInt8)
      (hm : modrmMod modrm = 3) (imm : BitVec 32) :
      MulRegInput s (0x69 :: modrm :: immBytes 32 imm)
        (imulR32R32Imm32Effect s.RIP 6 (gprNumber 0 0 (modrmReg modrm))
          (gprNumber 0 0 (modrmRm modrm)) imm s)
  | imulR32R32Imm32Rex (rex : UInt8) (hr : RexNoWPrefix rex.toBitVec) (modrm : UInt8)
      (hm : modrmMod modrm = 3) (imm : BitVec 32) :
      MulRegInput s (rex :: 0x69 :: modrm :: immBytes 32 imm)
        (imulR32R32Imm32Effect s.RIP 7 (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
          (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm s)

abbrev MulRegArmed : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s : X86.State σ} {bytes : List UInt8} {E : X86Proofs.Effect},
    MulRegInput s bytes E → IRQ.Armed s → CodeIn (codeRange s.RIP bytes) s →
    ∃ t, X86.Machine.step s translation events = some (.next t) ∧ IRQ.Armed t ∧ E.Holds s t

end Kernel.Proofs.Direct.UserStepBus
