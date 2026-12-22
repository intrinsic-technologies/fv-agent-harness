import Kernel.Proofs.PrepPciRegs
import Kernel.Proofs.PrepPciLatch
import Kernel.Proofs.PrepCertRegisters

namespace Kernel.Proofs.Direct.PrepPci
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

theorem cmpEax_prep (v : BitVec 32) : PrepCert.Verified (cmpEax v) := by
  apply PrepCert.Form.flagOp_ok
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.cmp_eax_imm32_step s h v hc lo

theorem cmpAx_prep (v : BitVec 8) : PrepCert.Verified (cmpAx v) := by
  apply PrepCert.Form.flagOp_ok
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.cmp_r16_imm8_step s h 0xf8 v rfl rfl hc lo

theorem testAx_prep : PrepCert.Verified testAx := by
  apply PrepCert.Form.flagOp_ok
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.test_r16_r16_step s h 0xc0 rfl hc lo

theorem andEax_prep (v : BitVec 32) : PrepCert.Verified (andEax v) := by
  apply PrepCert.Form.alu_ok (.inr rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.and_eax_imm32_step s h v hc lo

theorem testEax_prep (v : BitVec 32) : PrepCert.Verified (testEax v) := by
  apply PrepCert.Form.flagOp_ok
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.test_eax_imm32_step s h v hc lo

theorem testAl_prep (v : BitVec 8) : PrepCert.Verified (testAl v) := by
  apply PrepCert.Form.flagOp_ok
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.test_al_imm8_step s h v hc lo

theorem notEax_prep : PrepCert.Verified notEax := by
  apply PrepCert.Form.assign_ok (.inr rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.not_r32_step s h 0xd0 rfl rfl hc lo

theorem shl32_prep (m v : UInt8) (hm : modrmMod m = 3) (hu : modrmReg m = 4) :
    PrepCert.Verified (shl32 m v) := by
  apply PrepCert.Form.alu_ok (.inr rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.shl_r32_imm8_step s h m v hm hu hc lo

theorem or32_prep (m : UInt8) (hm : modrmMod m = 3) : PrepCert.Verified (or32 m) := by
  apply PrepCert.Form.alu_ok (.inr rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.or_r32_r32_step s h m hm hc lo

theorem or32X_prep (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : PrepCert.Verified (or32X rex m) := by
  apply PrepCert.Form.alu_ok (.inr rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.or_r32_r32_rex_step s h rex m hr hm hc lo

theorem orImm32_prep (m : UInt8) (v : BitVec 32) (hm : modrmMod m = 3) (hu : modrmReg m = 1) :
    PrepCert.Verified (orImm32 m v) := by
  apply PrepCert.Form.alu_ok (.inr rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.or_r32_imm32_step s h m v hm hu hc lo

end Kernel.Proofs.Direct.PrepPci
