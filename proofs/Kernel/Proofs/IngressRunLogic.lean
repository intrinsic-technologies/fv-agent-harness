import Kernel.Proofs.PrepPciLatch
import Kernel.Proofs.PrepPciRegs
import X86Proofs.Instructions.Xor.Generated.Imm8.Step
import X86Proofs.Instructions.Xor.Generated.AccImm32.Step
import X86Proofs.Instructions.And.Generated.RR.Step
import X86Proofs.Instructions.And.Generated.Imm32.Step
import Kernel.Proofs.SlotModelForms

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace IngressFilter
irq_rule X86Proofs.xor_eax_imm32_step
irq_rule X86Proofs.xor_r32_imm8_step
irq_rule X86Proofs.and_r32_r32_step
irq_rule X86Proofs.and_r32_imm32_rex_step

def xorEax (v : BitVec 32) : Form :=
  Form.alu (0x35 :: immBytes 32 v) 0 1 fun x q =>
    xorSpec (oracleBit q) (x.regs[0].setWidth 32) (v.signExtend 32)

theorem xorEax_ok (v : BitVec 32) : Verified (xorEax v) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.xor_eax_imm32_step s h v hc lo

def xorImm8 (m : UInt8) (v : BitVec 8) : Form :=
  Form.alu (0x83 :: m :: immBytes 8 v) (gprNumber 0 0 (modrmRm m)) 1 fun x q =>
    xorSpec (oracleBit q) ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32) (v.signExtend 32)

theorem xorImm8_ok (m : UInt8) (v : BitVec 8) (hm : modrmMod m = 3)
    (hu : modrmReg m = 6) : Verified (xorImm8 m v) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.xor_r32_imm8_step s h m v hm hu hc lo

def and32 (m : UInt8) : Form :=
  Form.alu [0x21,m] (gprNumber 0 0 (modrmRm m)) 1 fun x q =>
    andSpec (oracleBit q) ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32)
      ((x.reg (gprNumber 0 0 (modrmReg m))).setWidth 32)

theorem and32_ok (m : UInt8) (hm : modrmMod m = 3) : Verified (and32 m) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.and_r32_r32_step s h m hm hc lo

def andImm32X (rex m : UInt8) (v : BitVec 32) : Form :=
  Form.alu (rex :: 0x81 :: m :: immBytes 32 v) (rmReg rex m) 1 fun x q =>
    andSpec (oracleBit q) ((x.reg (rmReg rex m)).setWidth 32) (v.signExtend 32)

theorem andImm32X_ok (rex m : UInt8) (v : BitVec 32) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 4) : Verified (andImm32X rex m v) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.and_r32_imm32_rex_step s h rex m v hr hm hu hc lo

end IngressFilter

namespace SlotModel
slot_rule IngressFilter.xorEax_ok
slot_rule IngressFilter.xorImm8_ok
slot_rule IngressFilter.and32_ok
slot_rule IngressFilter.andImm32X_ok
slot_rule PrepPci.shl32_ok
slot_rule PrepPci.or32_ok
slot_rule PrepPci.or32X_ok
slot_rule PrepPci.andEax_ok

end SlotModel
end Kernel.Proofs.Direct
