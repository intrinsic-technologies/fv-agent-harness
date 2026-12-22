import Kernel.Proofs.DirectRegs
import X86Proofs.Instructions.Imul.Generated.RRImm8.Step
import X86Proofs.Instructions.Neg.Generated.R.Step

namespace Kernel.Proofs.Direct.ProcRecovery
open X86 X86.Helpers X86.Machine X86Proofs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

irq_rule X86Proofs.imul_r_r_imm8_step
irq_rule X86Proofs.neg_r64_step
irq_rule X86Proofs.test_r16_r16_rex_step

def imul32Imm8X (rex m : UInt8) (v : BitVec 8) : Form :=
  Form.alu (rex :: 0x6b :: m :: immBytes 8 v) (srcReg rex m) 4 fun x q =>
    imulSpec (fun i => oracleBit (oracleSkip q i))
      ((x.reg (rmReg rex m)).setWidth 32) (v.signExtend 32)

theorem imul32Imm8X_ok (rex m : UInt8) (v : BitVec 8)
    (hr : RexNoWPrefix rex.toBitVec) (hm : modrmMod m = 3) :
    Verified (imul32Imm8X rex m v) := by
  apply Form.aluInput_ok (.inr rfl)
  intro _ s h hc lo
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.imul_r_r_imm8_step s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) m hm v hc lo
  simp only [sc,Operand.read_reg32] at step
  exact step

def test16X (rex m : UInt8) : Form :=
  Form.flagOp [0x66,rex,0x85,m] 1 fun x q =>
    testSpec (oracleBit q) ((x.reg (rmReg rex m)).setWidth 16)
      ((x.reg (srcReg rex m)).setWidth 16)

theorem test16X_ok (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (test16X rex m) := by
  apply Form.flagOp_ok
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.test_r16_r16_rex_step s h rex m hr hm hc lo

def neg64 (rex m : UInt8) : Form :=
  Form.alu [rex,0xf7,m] (rmReg rex m) 0 fun x _ => negSpec (x.reg (rmReg rex m))

theorem neg64_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 3) : Verified (neg64 rex m) := by
  apply Form.alu_ok (.inl rfl)
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.neg_r64_step s h rex m hr hm hu hc lo
  simp only [Operand.read_reg64] at step
  exact step

theorem neg_value (a : Addr) : (negSpec a).1 = -a := rfl

theorem ip206016 : Site 0x206016 (imul32Imm8X 0x41 0xce 0x38) :=
  ⟨imul32Imm8X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip206044 : Site 0x206044 (test16X 0x45 0xf6) :=
  ⟨test16X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip206063 : Site 0x206063 (neg64 0x49 0xd8) :=
  ⟨neg64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.ProcRecovery
