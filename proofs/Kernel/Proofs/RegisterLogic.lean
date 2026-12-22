import Kernel.Proofs.Registers
import X86Proofs.Instructions.Test.Generated.RR.Step
import X86Proofs.Instructions.Shr.Generated.R.Step
import X86Proofs.Instructions.Or.Generated.Imm8.Step
import X86Proofs.Instructions.Or.Generated.Imm32.Step

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

irq_rule X86Proofs.test_r64_r64_step
irq_rule X86Proofs.shr_r64_imm8_step
irq_rule X86Proofs.or_r64_imm8_step
irq_rule X86Proofs.or_r64_imm32_step

def test64 (rex m : UInt8) : Form :=
  flagOp [rex,0x85,m] 1 fun x q =>
    testSpec (oracleBit q) (x.reg (rmReg rex m)) (x.reg (srcReg rex m))

theorem test64_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (test64 rex m) := by
  apply flagOp_ok
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.test_r64_r64_step s h rex m hr hm hc lo
  simp only [Operand.read_reg64] at step
  exact step

def shr64 (rex m : UInt8) (v : UInt8) : Form :=
  alu [rex,0xc1,m,v] (rmReg rex m) (shrOracleBits (shiftCount 64 v.toBitVec)) fun x q =>
    let c := shiftCount 64 v.toBitVec
    shrSpec (StatusFlags.ofRFLAGS x.flags) (oracleBit q) (shrOracleAF q c) c (x.reg (rmReg rex m))

theorem shr64_ok (rex m : UInt8) (v : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 5) : Verified (shr64 rex m v) := by
  apply alu_ok (.inl rfl)
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.shr_r64_imm8_step s h rex m v hr hm hu hc lo
  simp only [Operand.read_reg64] at step
  exact step

def orImm8 (rex m : UInt8) (v : BitVec 8) : Form :=
  alu (rex :: 0x83 :: m :: immBytes 8 v) (rmReg rex m) 1 fun x q =>
    orSpec (oracleBit q) (x.reg (rmReg rex m)) (v.signExtend 64)

theorem orImm8_ok (rex m : UInt8) (v : BitVec 8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 1) : Verified (orImm8 rex m v) := by
  apply alu_ok (.inl rfl)
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.or_r64_imm8_step s h rex m v hr hm hu hc lo
  simp only [Operand.read_reg64] at step
  exact step

def orImm32 (rex m : UInt8) (v : BitVec 32) : Form :=
  alu (rex :: 0x81 :: m :: immBytes 32 v) (rmReg rex m) 1 fun x q =>
    orSpec (oracleBit q) (x.reg (rmReg rex m)) (v.signExtend 64)

theorem orImm32_ok (rex m : UInt8) (v : BitVec 32) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 1) : Verified (orImm32 rex m v) := by
  apply alu_ok (.inl rfl)
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.or_r64_imm32_step s h rex m v hr hm hu hc lo
  simp only [Operand.read_reg64] at step
  exact step

end Kernel.Proofs.Direct.Form
