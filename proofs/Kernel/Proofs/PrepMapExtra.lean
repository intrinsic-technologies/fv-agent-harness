import Kernel.Proofs.PrepMapRegs
import X86Proofs.Instructions.And.Generated.Imm8.Step
import X86Proofs.Instructions.Test.Generated.Imm32.Step
import Kernel.Proofs.PrepPciRegs

namespace Kernel.Proofs.Direct.PrepMap

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7600000

irq_rule X86Proofs.and_r32_imm8_step
irq_rule X86Proofs.test_r32_imm32_rex_step
irq_rule X86Proofs.add_r32_imm8_step

def and32Imm8 (m : UInt8) (v : BitVec 8) : Form :=
  Form.alu (0x83 :: m :: immBytes 8 v) (gprNumber 0 0 (modrmRm m)) 1 fun x q =>
    andSpec (oracleBit q) ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32) (v.signExtend 32)

theorem and32Imm8_ok (m : UInt8) (v : BitVec 8)
    (hm : modrmMod m = 3) (hu : modrmReg m = 4) :
    Verified (and32Imm8 m v) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.and_r32_imm8_step s h m v hm hu hc lo

def not32 (m : UInt8) : Form :=
  Form.assign [0xf7,m] (gprNumber 0 0 (modrmRm m)) fun x =>
    notSpec ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32)

theorem not32_ok (m : UInt8) (hm : modrmMod m = 3) (hu : modrmReg m = 2) :
    Verified (not32 m) := by
  apply Form.assign_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.not_r32_step s h m hm hu hc lo

def test32Imm32X (rex m : UInt8) (v : BitVec 32) : Form :=
  Form.flagOp (rex :: 0xf7 :: m :: immBytes 32 v) 1 fun x q =>
    testSpec (oracleBit q) ((x.reg (rmReg rex m)).setWidth 32) (v.signExtend 32)

def add32Imm8 (m : UInt8) (v : BitVec 8) : Form :=
  Form.alu (0x83 :: m :: immBytes 8 v) (gprNumber 0 0 (modrmRm m)) 0 fun x _ =>
    addSpec ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32) (v.signExtend 32)

theorem add32Imm8_ok (m : UInt8) (v : BitVec 8)
    (hm : modrmMod m = 3) (hu : modrmReg m = 0) :
    Verified (add32Imm8 m v) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.add_r32_imm8_step s h m v hm hu hc lo

end Kernel.Proofs.Direct.PrepMap
