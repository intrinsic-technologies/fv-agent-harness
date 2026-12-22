import Kernel.Proofs.Registers
import X86Proofs.Instructions.Add.Generated.RR.Step
import X86Proofs.Instructions.Add.Generated.Imm32.Step
import X86Proofs.Instructions.Cmp.Generated.Imm32.Step
import X86Proofs.Instructions.Cmp.Generated.Imm8.Step
import X86Proofs.Instructions.Inc.Generated.R.Step

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

irq_rule X86Proofs.add_r64_r64_step
irq_rule X86Proofs.add_r64_imm32_step
irq_rule X86Proofs.cmp_r64_imm32_step
irq_rule X86Proofs.cmp_r32_imm8_step
irq_rule X86Proofs.inc_r64_step
irq_rule X86Proofs.inc_r32_step

def add64 (rex m : UInt8) : Form :=
  alu [rex,0x01,m] (rmReg rex m) 0 fun x _ =>
    addSpec (x.reg (rmReg rex m)) (x.reg (srcReg rex m))

theorem add64_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (add64 rex m) := by
  apply alu_ok (.inl rfl)
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.add_r64_r64_step s h rex m hr hm hc lo
  simp only [Operand.read_reg64] at step
  exact step

def addImm32 (rex m : UInt8) (v : BitVec 32) : Form :=
  alu (rex :: 0x81 :: m :: immBytes 32 v) (rmReg rex m) 0 fun x _ =>
    addSpec (x.reg (rmReg rex m)) (v.signExtend 64)

theorem addImm32_ok (rex m : UInt8) (v : BitVec 32) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 0) : Verified (addImm32 rex m v) := by
  apply alu_ok (.inl rfl)
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.add_r64_imm32_step s h rex m v hr hm hu hc lo
  simp only [Operand.read_reg64] at step
  exact step

def cmpImm32 (rex m : UInt8) (v : BitVec 32) : Form :=
  flagOp (rex :: 0x81 :: m :: immBytes 32 v) 0 fun x _ =>
    cmpSpec (x.reg (rmReg rex m)) (v.signExtend 64)

theorem cmpImm32_ok (rex m : UInt8) (v : BitVec 32) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 7) : Verified (cmpImm32 rex m v) := by
  apply flagOp_ok
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.cmp_r64_imm32_step s h rex m v hr hm hu hc lo
  simp only [Operand.read_reg64] at step
  exact step

def cmp32 (m : UInt8) (v : BitVec 8) : Form :=
  flagOp (0x83 :: m :: immBytes 8 v) 0 fun x _ =>
    cmpSpec ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32) (v.signExtend 32)

theorem cmp32_ok (m : UInt8) (v : BitVec 8)
    (hm : modrmMod m = 3) (hu : modrmReg m = 7) : Verified (cmp32 m v) := by
  apply flagOp_ok
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.cmp_r32_imm8_step s h m v hm hu hc lo
  exact step

def inc64 (rex m : UInt8) : Form :=
  alu [rex,0xff,m] (rmReg rex m) 0 fun x _ =>
    incSpec (StatusFlags.ofRFLAGS x.flags) (x.reg (rmReg rex m))

theorem inc64_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 0) : Verified (inc64 rex m) := by
  apply alu_ok (.inl rfl)
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.inc_r64_step s h rex m hr hm hu hc lo
  simp only [Operand.read_reg64] at step
  exact step

def inc32 (m : UInt8) : Form :=
  alu [0xff,m] (gprNumber 0 0 (modrmRm m)) 0 fun x _ =>
    incSpec (StatusFlags.ofRFLAGS x.flags) ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32)

theorem inc32_ok (m : UInt8)
    (hm : modrmMod m = 3) (hu : modrmReg m = 0) : Verified (inc32 m) := by
  apply alu_ok (.inr rfl)
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.inc_r32_step s h m hm hu hc lo
  exact step

end Kernel.Proofs.Direct.Form
