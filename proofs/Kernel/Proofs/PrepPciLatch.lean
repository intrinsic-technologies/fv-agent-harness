import Kernel.Proofs.RegisterLogic
import Kernel.Proofs.LogicRules
import Kernel.Proofs.PrepPciTopology

namespace Kernel.Proofs.Direct.PrepPci
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

irq_rule X86Proofs.shl_r32_imm8_step
irq_rule X86Proofs.or_r32_r32_step
irq_rule X86Proofs.or_r32_r32_rex_step
irq_rule X86Proofs.or_r32_imm32_step

def shl32 (m v : UInt8) : Form :=
  Form.alu [0xc1,m,v] (gprNumber 0 0 (modrmRm m))
    (shlOracleBits (shiftCount 32 v.toBitVec)) fun x q =>
    let c := shiftCount 32 v.toBitVec
    shlSpec (StatusFlags.ofRFLAGS x.flags) (oracleBit q) (shlOracleAF q c) c
      ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32)

theorem shl32_ok (m v : UInt8) (hm : modrmMod m = 3) (hu : modrmReg m = 4) :
    Verified (shl32 m v) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.shl_r32_imm8_step s h m v hm hu hc lo

def or32 (m : UInt8) : Form :=
  Form.alu [0x09,m] (gprNumber 0 0 (modrmRm m)) 1 fun x q =>
    orSpec (oracleBit q) ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32)
      ((x.reg (gprNumber 0 0 (modrmReg m))).setWidth 32)

theorem or32_ok (m : UInt8) (hm : modrmMod m = 3) : Verified (or32 m) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.or_r32_r32_step s h m hm hc lo

def or32X (rex m : UInt8) : Form :=
  Form.alu [rex,0x09,m] (rmReg rex m) 1 fun x q =>
    orSpec (oracleBit q) ((x.reg (rmReg rex m)).setWidth 32) ((x.reg (srcReg rex m)).setWidth 32)

theorem or32X_ok (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (or32X rex m) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.or_r32_r32_rex_step s h rex m hr hm hc lo

def orImm32 (m : UInt8) (v : BitVec 32) : Form :=
  Form.alu (0x81 :: m :: immBytes 32 v) (gprNumber 0 0 (modrmRm m)) 1 fun x q =>
    orSpec (oracleBit q) ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32) (v.signExtend 32)

theorem orImm32_ok (m : UInt8) (v : BitVec 32) (hm : modrmMod m = 3) (hu : modrmReg m = 1) :
    Verified (orImm32 m v) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.or_r32_imm32_step s h m v hm hu hc lo

theorem sibling_latch (j : Nat) :
    (BitVec.ofNat 32 (endpoint + j*8) <<< 8 ||| 0x80000000) = (siblingAddr j).toBitVec := by
  unfold siblingAddr
  rw [UInt32.toBitVec_or,UInt32.toBitVec_shiftLeft]
  rfl

end Kernel.Proofs.Direct.PrepPci
