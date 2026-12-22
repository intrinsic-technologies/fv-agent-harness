import Kernel.Proofs.Registers
import X86Proofs.Instructions.Add.Generated.AccImm32.Step
import X86Proofs.Instructions.Neg.Generated.R.Step
import X86Proofs.Instructions.And.Generated.Imm32.Step

namespace Kernel.Proofs.Direct.PrepMemory
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

irq_rule X86Proofs.add_eax_imm32_step
irq_rule X86Proofs.neg_r32_step
irq_rule X86Proofs.and_r32_imm32_step

def addEax (v : BitVec 32) : Form :=
  Form.alu (0x05 :: immBytes 32 v) 0 0 fun x _ =>
    addSpec ((x.reg 0).setWidth 32) (v.signExtend 32)

theorem addEax_ok (v : BitVec 32) : Verified (addEax v) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.add_eax_imm32_step s h v hc lo

def neg32 (m : UInt8) : Form :=
  Form.alu [0xf7,m] (gprNumber 0 0 (modrmRm m)) 0 fun x _ =>
    negSpec ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32)

theorem neg32_ok (m : UInt8) (hm : modrmMod m = 3) (hu : modrmReg m = 3) :
    Verified (neg32 m) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.neg_r32_step s h m hm hu hc lo

def andImm32 (m : UInt8) (v : BitVec 32) : Form :=
  Form.alu (0x81 :: m :: immBytes 32 v) (gprNumber 0 0 (modrmRm m)) 1 fun x q =>
    andSpec (oracleBit q) ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32) (v.signExtend 32)

theorem andImm32_ok (m : UInt8) (v : BitVec 32)
    (hm : modrmMod m = 3) (hu : modrmReg m = 4) : Verified (andImm32 m v) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.and_r32_imm32_step s h m v hm hu hc lo

theorem tools_end_code : Encoded 0x20aba1 (addEax 0xb00000).bytes := by decide +kernel
theorem pad_neg_code : Encoded 0x20ac0c (neg32 0xda).bytes := by decide +kernel
theorem pad_mask_code : Encoded 0x20ac0e (andImm32 0xe2 0xfff).bytes := by decide +kernel

end Kernel.Proofs.Direct.PrepMemory
