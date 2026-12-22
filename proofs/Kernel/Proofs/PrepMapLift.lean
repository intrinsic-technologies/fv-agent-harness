import Kernel.Proofs.PrepMapExtra
import Kernel.Proofs.PrepCertRegisters

namespace Kernel.Proofs.Direct.PrepMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem test32_prep (m : UInt8)
    (hm : modrmMod m = 3) :
    PrepCert.Verified (test32 m) := by
  apply PrepCert.Form.flagOp_ok
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.test_r32_r32_step s h m hm hc lo

theorem test32X_prep (rex m : UInt8)
    (hr : RexNoWPrefix rex.toBitVec) (hm : modrmMod m = 3) :
    PrepCert.Verified (test32X rex m) := by
  apply PrepCert.Form.flagOp_ok
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.test_r32_r32_rex_step s h rex m hr hm hc lo

theorem cmpReg32_prep (m : UInt8)
    (hm : modrmMod m = 3) :
    PrepCert.Verified (cmpReg32 m) := by
  apply PrepCert.Form.flagOp_ok
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.cmp_r32_r32_step s h m hm hc lo

theorem cmpReg32X_prep (rex m : UInt8)
    (hr : RexNoWPrefix rex.toBitVec) (hm : modrmMod m = 3) :
    PrepCert.Verified (cmpReg32X rex m) := by
  apply PrepCert.Form.flagOp_ok
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.cmp_r32_r32_rex_step s h rex m hr hm hc lo

theorem add32_prep (m : UInt8)
    (hm : modrmMod m = 3) :
    PrepCert.Verified (add32 m) := by
  apply PrepCert.Form.alu_ok (.inr rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.add_r32_r32_step s h m hm hc lo

theorem add32X_prep (rex m : UInt8)
    (hr : RexNoWPrefix rex.toBitVec) (hm : modrmMod m = 3) :
    PrepCert.Verified (add32X rex m) := by
  apply PrepCert.Form.alu_ok (.inr rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.add_r32_r32_rex_step s h rex m hr hm hc lo

theorem sub32_prep (m : UInt8)
    (hm : modrmMod m = 3) :
    PrepCert.Verified (sub32 m) := by
  apply PrepCert.Form.alu_ok (.inr rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.sub_r32_r32_step s h m hm hc lo

theorem sub32X_prep (rex m : UInt8)
    (hr : RexNoWPrefix rex.toBitVec) (hm : modrmMod m = 3) :
    PrepCert.Verified (sub32X rex m) := by
  apply PrepCert.Form.alu_ok (.inr rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.sub_r32_r32_rex_step s h rex m hr hm hc lo

theorem cmpImm32_prep (m : UInt8) (v : BitVec 32)
    (hm : modrmMod m = 3) (hu : modrmReg m = 7) :
    PrepCert.Verified (cmpImm32 m v) := by
  apply PrepCert.Form.flagOp_ok
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.cmp_r32_imm32_step s h m v hm hu hc lo

theorem cmpImm32X_prep (rex m : UInt8) (v : BitVec 32)
    (hr : RexNoWPrefix rex.toBitVec) (hm : modrmMod m = 3) (hu : modrmReg m = 7) :
    PrepCert.Verified (cmpImm32X rex m v) := by
  apply PrepCert.Form.flagOp_ok
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.cmp_r32_imm32_rex_step s h rex m v hr hm hu hc lo

theorem lea32_prep (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : PrepCert.Verified (lea32 r am) := by
  apply PrepCert.Form.assign_ok (.inr rfl)
  intro _ _ s h hc lo
  have len : (0x8d :: am.modrm r :: am.tail).length = 2 + am.tail.length := by
    simp; omega
  rw [len] at lo ⊢
  have step := IRQ.Library.X86Proofs.lea_r32_m_step s h [] (by simp) (by simp)
    rfl rfl rfl rfl r am hv (AddrContext.legacy _ am hx hb) hc lo
  rw [PrepCert.effective] at step
  exact step

theorem lea32X_prep (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    PrepCert.Verified (lea32X rex r am) := by
  apply PrepCert.Form.assign_ok (.inr rfl)
  intro _ _ s h hc lo
  have len : (rex :: 0x8d :: am.modrm r :: am.tail).length = 3 + am.tail.length := by
    simp; omega
  rw [len] at lo ⊢
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.lea_r32_m_step s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    (by rw [sc]; exact hr.operand_size s.DS) (by rw [sc]; rfl)
    (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact AddrContext.rex _ _ am hx hb) hc lo
  simp only [sc,PrepCert.effective] at step
  exact step

theorem cmov32_prep (cc : BitVec 4) (m : UInt8) (hm : modrmMod m = 3) :
    PrepCert.Verified (cmov32 cc m) := by
  apply PrepCert.Form.assign_ok (.inr rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.cmov_r_r_step s h [] (by simp) (by simp)
    32 (.inr rfl) rfl rfl rfl cc m hm hc lo

theorem cmov32X_prep (rex : UInt8) (cc : BitVec 4) (m : UInt8)
    (hr : RexNoWPrefix rex.toBitVec) (hm : modrmMod m = 3) : PrepCert.Verified (cmov32X rex cc m) := by
  apply PrepCert.Form.assign_ok (.inr rfl)
  intro _ _ s h hc lo
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.cmov_r_r_step s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) cc m hm hc lo
  simp only [sc] at step
  exact step

theorem and32Imm8_prep (m : UInt8) (v : BitVec 8)
    (hm : modrmMod m = 3) (hu : modrmReg m = 4) :
    PrepCert.Verified (and32Imm8 m v) := by
  apply PrepCert.Form.alu_ok (.inr rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.and_r32_imm8_step s h m v hm hu hc lo

theorem not32_prep (m : UInt8) (hm : modrmMod m = 3) (hu : modrmReg m = 2) :
    PrepCert.Verified (not32 m) := by
  apply PrepCert.Form.assign_ok (.inr rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.not_r32_step s h m hm hu hc lo

theorem test32Imm32X_prep (rex m : UInt8) (v : BitVec 32)
    (hr : RexNoWPrefix rex.toBitVec) (hm : modrmMod m = 3) (hu : modrmReg m = 0) :
    PrepCert.Verified (test32Imm32X rex m v) := by
  apply PrepCert.Form.flagOp_ok
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.test_r32_imm32_rex_step s h rex m v hr hm hu hc lo

theorem add32Imm8_prep (m : UInt8) (v : BitVec 8)
    (hm : modrmMod m = 3) (hu : modrmReg m = 0) :
    PrepCert.Verified (add32Imm8 m v) := by
  apply PrepCert.Form.alu_ok (.inr rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.add_r32_imm8_step s h m v hm hu hc lo

end Kernel.Proofs.Direct.PrepMap
