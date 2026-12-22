import Kernel.Proofs.RegisterArith
import Kernel.Proofs.RegisterLogic
import X86Proofs.Instructions.And.Generated.AccImm32.Step
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Step
import X86Proofs.Instructions.Test.Generated.AccImm32.Step
import X86Proofs.Instructions.Test.Generated.AccImm8.Step
import X86Proofs.Instructions.Not.Generated.R.Step

namespace Kernel.Proofs.Direct.PrepPci
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

irq_rule X86Proofs.cmp_eax_imm32_step
irq_rule X86Proofs.cmp_r16_imm8_step
irq_rule X86Proofs.test_r16_r16_step
irq_rule X86Proofs.and_eax_imm32_step
irq_rule X86Proofs.test_eax_imm32_step
irq_rule X86Proofs.test_al_imm8_step
irq_rule X86Proofs.not_r32_step

def cmpEax (v : BitVec 32) : Form :=
  Form.flagOp (0x3d :: immBytes 32 v) 0 fun x _ =>
    cmpSpec (x.regs[0].setWidth 32) (v.signExtend 32)

theorem cmpEax_ok (v : BitVec 32) : Verified (cmpEax v) := by
  apply Form.flagOp_ok
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.cmp_eax_imm32_step s h v hc lo

def cmpAx (v : BitVec 8) : Form :=
  Form.flagOp (0x66 :: 0x83 :: 0xf8 :: immBytes 8 v) 0 fun x _ =>
    cmpSpec (x.regs[0].setWidth 16) (v.signExtend 16)

theorem cmpAx_ok (v : BitVec 8) : Verified (cmpAx v) := by
  apply Form.flagOp_ok
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.cmp_r16_imm8_step s h 0xf8 v rfl rfl hc lo

def testAx : Form :=
  Form.flagOp [0x66,0x85,0xc0] 1 fun x q =>
    testSpec (oracleBit q) (x.regs[0].setWidth 16) (x.regs[0].setWidth 16)

def andEax (v : BitVec 32) : Form :=
  Form.alu (0x25 :: immBytes 32 v) 0 1 fun x q =>
    andSpec (oracleBit q) (x.regs[0].setWidth 32) (v.signExtend 32)

theorem andEax_ok (v : BitVec 32) : Verified (andEax v) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.and_eax_imm32_step s h v hc lo

def testEax (v : BitVec 32) : Form :=
  Form.flagOp (0xa9 :: immBytes 32 v) 1 fun x q =>
    testSpec (oracleBit q) (x.regs[0].setWidth 32) (v.signExtend 32)

theorem testEax_ok (v : BitVec 32) : Verified (testEax v) := by
  apply Form.flagOp_ok
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.test_eax_imm32_step s h v hc lo

def testAl (v : BitVec 8) : Form :=
  Form.flagOp (0xa8 :: immBytes 8 v) 1 fun x q =>
    testSpec (oracleBit q) (x.regs[0].setWidth 8) (v.signExtend 8)

theorem testAl_ok (v : BitVec 8) : Verified (testAl v) := by
  apply Form.flagOp_ok
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.test_al_imm8_step s h v hc lo

def notEax : Form :=
  Form.assign [0xf7,0xd0] 0 fun x => notSpec (x.regs[0].setWidth 32)

theorem notEax_ok : Verified notEax := by
  apply Form.assign_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.not_r32_step s h 0xd0 rfl rfl hc lo

end Kernel.Proofs.Direct.PrepPci
