import Kernel.Proofs.PrepCertRegisters
import Kernel.Proofs.RegisterExtra

namespace Kernel.Proofs.Direct.PrepCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace Form
open Direct.Form (assign alu flagOp imm32X subImm8 mulImm32 shiftCL)

irq_rule X86Proofs.mov_r32_r32_rex_step
irq_rule X86Proofs.xor_r32_r32_rex_step
irq_rule X86Proofs.add_r32_imm8_rex_step
irq_rule X86Proofs.cmp_r32_imm8_rex_step

theorem imm32X_ok (rex op : UInt8) (v : BitVec 32)
    (hr : RexNoWPrefix rex.toBitVec) (hop : MovImmOpcode op) : Verified (imm32X rex op v) := by
  apply assign_ok (.inr rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.mov_r32_imm32_rex_step s h rex op hr hop v hc lo

def move32X (rex m : UInt8) : Form :=
  assign [rex,0x89,m] (rmReg rex m) fun x => (x.reg (srcReg rex m)).setWidth 32

theorem move32X_ok (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (move32X rex m) := by
  apply assign_ok (.inr rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.mov_r32_r32_rex_step s h rex m hr hm hc lo

def xor32X (rex m : UInt8) : Form :=
  alu [rex,0x31,m] (rmReg rex m) 1 fun x q =>
    xorSpec (oracleBit q) ((x.reg (rmReg rex m)).setWidth 32) ((x.reg (srcReg rex m)).setWidth 32)

theorem xor32X_ok (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (xor32X rex m) := by
  apply alu_ok (.inr rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.xor_r32_r32_rex_step s h rex m hr hm hc lo

def add32Imm8X (rex m : UInt8) (v : BitVec 8) : Form :=
  alu (rex :: 0x83 :: m :: immBytes 8 v) (rmReg rex m) 0 fun x _ =>
    addSpec ((x.reg (rmReg rex m)).setWidth 32) (v.signExtend 32)

theorem add32Imm8X_ok (rex m : UInt8) (v : BitVec 8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 0) : Verified (add32Imm8X rex m v) := by
  apply alu_ok (.inr rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.add_r32_imm8_rex_step s h rex m v hr hm hu hc lo

def cmp32X (rex m : UInt8) (v : BitVec 8) : Form :=
  flagOp (rex :: 0x83 :: m :: immBytes 8 v) 0 fun x _ =>
    cmpSpec ((x.reg (rmReg rex m)).setWidth 32) (v.signExtend 32)

theorem cmp32X_ok (rex m : UInt8) (v : BitVec 8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 7) : Verified (cmp32X rex m v) := by
  apply flagOp_ok
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.cmp_r32_imm8_rex_step s h rex m v hr hm hu hc lo

theorem xor32X_bus (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Direct.Verified (xor32X rex m) := by
  apply Direct.Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.xor_r32_r32_rex_step s h rex m hr hm hc lo

theorem move32X_bus (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Direct.Verified (move32X rex m) := by
  apply Direct.Form.assign_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.mov_r32_r32_rex_step s h rex m hr hm hc lo

theorem add32Imm8X_bus (rex m : UInt8) (v : BitVec 8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 0) : Direct.Verified (add32Imm8X rex m v) := by
  apply Direct.Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.add_r32_imm8_rex_step s h rex m v hr hm hu hc lo

theorem cmp32X_bus (rex m : UInt8) (v : BitVec 8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 7) : Direct.Verified (cmp32X rex m v) := by
  apply Direct.Form.flagOp_ok
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.cmp_r32_imm8_rex_step s h rex m v hr hm hu hc lo

end Form
end Kernel.Proofs.Direct.PrepCert
