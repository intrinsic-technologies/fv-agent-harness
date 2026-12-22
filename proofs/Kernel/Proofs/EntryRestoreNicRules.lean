import Kernel.Proofs.PrepPciRegs
import Kernel.Proofs.PrepParamsByteRegs
import X86Proofs.Instructions.Cmp.Generated.RR.Step
import X86Proofs.Instructions.Bt.Generated.RR.Step
import X86Proofs.Instructions.And.Generated.AccImm8.Step

namespace Kernel.Proofs.Direct.EntryRestore.Nic
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

irq_rule X86Proofs.cmp_r16_r16_step
irq_rule X86Proofs.cmp_r16_r16_rex_step
irq_rule X86Proofs.cmp_r16_imm8_rex_step
irq_rule X86Proofs.bt_r_r_step
irq_rule X86Proofs.and_al_imm8_step

def cmp16 (m : UInt8) : Form :=
  Form.flagOp [0x66,0x39,m] 0 fun x _ =>
    cmpSpec ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 16)
      ((x.reg (gprNumber 0 0 (modrmReg m))).setWidth 16)

theorem cmp16_ok (m : UInt8) (hm : modrmMod m = 3) : Verified (cmp16 m) := by
  apply Form.flagOp_ok
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.cmp_r16_r16_step s h m hm hc lo

def cmp16X (rex m : UInt8) : Form :=
  Form.flagOp [0x66,rex,0x39,m] 0 fun x _ =>
    cmpSpec ((x.reg (rmReg rex m)).setWidth 16) ((x.reg (srcReg rex m)).setWidth 16)

theorem cmp16X_ok (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec) (hm : modrmMod m = 3) :
    Verified (cmp16X rex m) := by
  apply Form.flagOp_ok
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.cmp_r16_r16_rex_step s h rex m hr hm hc lo

def cmp16ImmX (rex m : UInt8) (v : BitVec 8) : Form :=
  Form.flagOp (0x66 :: rex :: 0x83 :: m :: immBytes 8 v) 0 fun x _ =>
    cmpSpec ((x.reg (rmReg rex m)).setWidth 16) (v.signExtend 16)

theorem cmp16ImmX_ok (rex m : UInt8) (v : BitVec 8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 7) : Verified (cmp16ImmX rex m v) := by
  apply Form.flagOp_ok
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.cmp_r16_imm8_rex_step s h rex m v hr hm hu hc lo

def bt32X (rex m : UInt8) : Form :=
  Form.flagOp [rex,0x0f,0xa3,m] 4 fun x q =>
    btSpec (fun i => oracleBit (oracleSkip q i)) (StatusFlags.ofRFLAGS x.flags)
      ((x.reg (rmReg rex m)).setWidth 32) ((x.reg (srcReg rex m)).setWidth 32)

theorem bt32X_ok (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec) (hm : modrmMod m = 3) :
    Verified (bt32X rex m) := by
  apply Form.flagOp_ok
  intro _ s h hc lo
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.bt_r_r_step s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp) 32 (.inr rfl)
    (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) m hm hc lo
  simp only [sc] at step
  exact step

def andAl (v : BitVec 8) : Form :=
  PrepParams.byteAlu (0x24 :: immBytes 8 v) 0 1 fun x q =>
    andSpec (oracleBit q) (x.regs[0].setWidth 8) (v.signExtend 8)

theorem andAl_ok (v : BitVec 8) : Verified (andAl v) := by
  apply PrepParams.RegStep.direct
  apply PrepParams.aluRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.and_al_imm8_step s h v hc lo

end Kernel.Proofs.Direct.EntryRestore.Nic
