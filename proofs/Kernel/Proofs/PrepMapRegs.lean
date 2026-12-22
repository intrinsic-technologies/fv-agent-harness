import Kernel.Proofs.ByteControl
import X86Proofs.Instructions.Sub.Generated.RR.Step
import X86Proofs.Instructions.Lea.Generated.RM.Step

namespace Kernel.Proofs.Direct.PrepMap

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7600000

irq_rule X86Proofs.test_r32_r32_step

def test32 (m : UInt8) : Form :=
  Form.flagOp [0x85,m] 1 fun x q =>
    testSpec (oracleBit q) ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32)
      ((x.reg (gprNumber 0 0 (modrmReg m))).setWidth 32)

theorem test32_ok (m : UInt8)
    (hm : modrmMod m = 3) :
    Verified (test32 m) := by
  apply Form.flagOp_ok
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.test_r32_r32_step s h m hm hc lo

irq_rule X86Proofs.test_r32_r32_rex_step

def test32X (rex m : UInt8) : Form :=
  Form.flagOp [rex,0x85,m] 1 fun x q =>
    testSpec (oracleBit q) ((x.reg (rmReg rex m)).setWidth 32)
      ((x.reg (srcReg rex m)).setWidth 32)

theorem test32X_ok (rex m : UInt8)
    (hr : RexNoWPrefix rex.toBitVec) (hm : modrmMod m = 3) :
    Verified (test32X rex m) := by
  apply Form.flagOp_ok
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.test_r32_r32_rex_step s h rex m hr hm hc lo

irq_rule X86Proofs.cmp_r32_r32_step

def cmpReg32 (m : UInt8) : Form :=
  Form.flagOp [0x39,m] 0 fun x _ =>
    cmpSpec ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32)
      ((x.reg (gprNumber 0 0 (modrmReg m))).setWidth 32)

theorem cmpReg32_ok (m : UInt8)
    (hm : modrmMod m = 3) :
    Verified (cmpReg32 m) := by
  apply Form.flagOp_ok
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.cmp_r32_r32_step s h m hm hc lo

irq_rule X86Proofs.cmp_r32_r32_rex_step

def cmpReg32X (rex m : UInt8) : Form :=
  Form.flagOp [rex,0x39,m] 0 fun x _ =>
    cmpSpec ((x.reg (rmReg rex m)).setWidth 32)
      ((x.reg (srcReg rex m)).setWidth 32)

theorem cmpReg32X_ok (rex m : UInt8)
    (hr : RexNoWPrefix rex.toBitVec) (hm : modrmMod m = 3) :
    Verified (cmpReg32X rex m) := by
  apply Form.flagOp_ok
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.cmp_r32_r32_rex_step s h rex m hr hm hc lo

irq_rule X86Proofs.add_r32_r32_step

def add32 (m : UInt8) : Form :=
  Form.alu [0x01,m] (gprNumber 0 0 (modrmRm m)) 0 fun x _ =>
    addSpec ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32)
      ((x.reg (gprNumber 0 0 (modrmReg m))).setWidth 32)

theorem add32_ok (m : UInt8)
    (hm : modrmMod m = 3) :
    Verified (add32 m) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.add_r32_r32_step s h m hm hc lo

irq_rule X86Proofs.add_r32_r32_rex_step

def add32X (rex m : UInt8) : Form :=
  Form.alu [rex,0x01,m] (rmReg rex m) 0 fun x _ =>
    addSpec ((x.reg (rmReg rex m)).setWidth 32)
      ((x.reg (srcReg rex m)).setWidth 32)

theorem add32X_ok (rex m : UInt8)
    (hr : RexNoWPrefix rex.toBitVec) (hm : modrmMod m = 3) :
    Verified (add32X rex m) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.add_r32_r32_rex_step s h rex m hr hm hc lo

irq_rule X86Proofs.sub_r32_r32_step

def sub32 (m : UInt8) : Form :=
  Form.alu [0x29,m] (gprNumber 0 0 (modrmRm m)) 0 fun x _ =>
    subSpec ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32)
      ((x.reg (gprNumber 0 0 (modrmReg m))).setWidth 32)

theorem sub32_ok (m : UInt8)
    (hm : modrmMod m = 3) :
    Verified (sub32 m) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.sub_r32_r32_step s h m hm hc lo

irq_rule X86Proofs.sub_r32_r32_rex_step

def sub32X (rex m : UInt8) : Form :=
  Form.alu [rex,0x29,m] (rmReg rex m) 0 fun x _ =>
    subSpec ((x.reg (rmReg rex m)).setWidth 32)
      ((x.reg (srcReg rex m)).setWidth 32)

theorem sub32X_ok (rex m : UInt8)
    (hr : RexNoWPrefix rex.toBitVec) (hm : modrmMod m = 3) :
    Verified (sub32X rex m) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.sub_r32_r32_rex_step s h rex m hr hm hc lo

irq_rule X86Proofs.cmp_r32_imm32_step

def cmpImm32 (m : UInt8) (v : BitVec 32) : Form :=
  Form.flagOp (0x81 :: m :: immBytes 32 v) 0 fun x _ =>
    cmpSpec ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32)
      (v.signExtend 32)

theorem cmpImm32_ok (m : UInt8) (v : BitVec 32)
    (hm : modrmMod m = 3) (hu : modrmReg m = 7) :
    Verified (cmpImm32 m v) := by
  apply Form.flagOp_ok
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.cmp_r32_imm32_step s h m v hm hu hc lo

irq_rule X86Proofs.cmp_r32_imm32_rex_step

def cmpImm32X (rex m : UInt8) (v : BitVec 32) : Form :=
  Form.flagOp (rex :: 0x81 :: m :: immBytes 32 v) 0 fun x _ =>
    cmpSpec ((x.reg (rmReg rex m)).setWidth 32)
      (v.signExtend 32)

theorem cmpImm32X_ok (rex m : UInt8) (v : BitVec 32)
    (hr : RexNoWPrefix rex.toBitVec) (hm : modrmMod m = 3) (hu : modrmReg m = 7) :
    Verified (cmpImm32X rex m v) := by
  apply Form.flagOp_ok
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.cmp_r32_imm32_rex_step s h rex m v hr hm hu hc lo

irq_rule X86Proofs.lea_r32_m_step

def lea32 (r : BitVec 3) (am : AddrMode) : Form :=
  Form.assign (0x8d :: am.modrm r :: am.tail) (gprNumber 0 0 r)
    fun x => leaSpec 32 (x.ea am (2 + am.tail.length))

theorem lea32_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (lea32 r am) := by
  apply Form.assign_ok (.inr rfl)
  intro _ s h hc lo
  have len : (0x8d :: am.modrm r :: am.tail).length = 2 + am.tail.length := by
    simp; omega
  rw [len] at lo ⊢
  have step := IRQ.Library.X86Proofs.lea_r32_m_step s h [] (by simp) (by simp)
    rfl rfl rfl rfl r am hv (AddrContext.legacy _ am hx hb) hc lo
  rw [effective] at step
  exact step

def lea32X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  Form.assign (rex :: 0x8d :: am.modrm r :: am.tail) (Form.operandReg rex r)
    fun x => leaSpec 32 (x.ea am (3 + am.tail.length))

theorem lea32X_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (lea32X rex r am) := by
  apply Form.assign_ok (.inr rfl)
  intro _ s h hc lo
  have len : (rex :: 0x8d :: am.modrm r :: am.tail).length = 3 + am.tail.length := by
    simp; omega
  rw [len] at lo ⊢
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.lea_r32_m_step s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    (by rw [sc]; exact hr.operand_size s.DS) (by rw [sc]; rfl)
    (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact AddrContext.rex _ _ am hx hb) hc lo
  simp only [sc,effective] at step
  exact step

def cmov32 (cc : BitVec 4) (m : UInt8) : Form :=
  Form.assign [0x0f,cmovOpcode cc,m] (gprNumber 0 0 (modrmReg m)) fun x =>
    cmovSpec (condHolds cc (StatusFlags.ofRFLAGS x.flags))
      ((x.reg (gprNumber 0 0 (modrmReg m))).setWidth 32)
      ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32)

theorem cmov32_ok (cc : BitVec 4) (m : UInt8) (hm : modrmMod m = 3) :
    Verified (cmov32 cc m) := by
  apply Form.assign_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.cmov_r_r_step s h [] (by simp) (by simp)
    32 (.inr rfl) rfl rfl rfl cc m hm hc lo

def cmov32X (rex : UInt8) (cc : BitVec 4) (m : UInt8) : Form :=
  Form.assign [rex,0x0f,cmovOpcode cc,m] (srcReg rex m) fun x =>
    cmovSpec (condHolds cc (StatusFlags.ofRFLAGS x.flags))
      ((x.reg (srcReg rex m)).setWidth 32) ((x.reg (rmReg rex m)).setWidth 32)

theorem cmov32X_ok (rex : UInt8) (cc : BitVec 4) (m : UInt8)
    (hr : RexNoWPrefix rex.toBitVec) (hm : modrmMod m = 3) : Verified (cmov32X rex cc m) := by
  apply Form.assign_ok (.inr rfl)
  intro _ s h hc lo
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.cmov_r_r_step s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) cc m hm hc lo
  simp only [sc] at step
  exact step

end Kernel.Proofs.Direct.PrepMap
