import Kernel.Proofs.DirectRegs
import X86Proofs.Instructions.Sub.Generated.RR.Step
import X86Proofs.Instructions.Sar.Generated.R.Step
import X86Proofs.Instructions.Imul.Generated.RR.Step

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

irq_rule X86Proofs.sub_r64_r64_step
irq_rule X86Proofs.sar_r64_imm8_step
irq_rule X86Proofs.imul_r_r_step

def sub64 (rex m : UInt8) : Form :=
  Form.alu [rex,0x29,m] (rmReg rex m) 0 fun x _ =>
    subSpec (x.reg (rmReg rex m)) (x.reg (srcReg rex m))

theorem sub64_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (sub64 rex m) := by
  apply Form.alu_ok (.inl rfl)
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.sub_r64_r64_step s h rex m hr hm hc lo
  simp only [Operand.read_reg64] at step
  exact step

def sar64 (rex m v : UInt8) : Form :=
  Form.alu [rex,0xc1,m,v] (rmReg rex m) (sarOracleBits (shiftCount 64 v.toBitVec)) fun x q =>
    let c := shiftCount 64 v.toBitVec
    sarSpec (StatusFlags.ofRFLAGS x.flags) (oracleBit q) (sarOracleAF q c) c (x.reg (rmReg rex m))

theorem sar64_ok (rex m v : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 7) : Verified (sar64 rex m v) := by
  apply Form.alu_ok (.inl rfl)
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.sar_r64_imm8_step s h rex m v hr hm hu hc lo
  simp only [Operand.read_reg64] at step
  exact step

def imul64 (rex m : UInt8) : Form :=
  Form.alu [rex,0x0f,0xaf,m] (srcReg rex m) 4 fun x q =>
    imulSpec (fun i => oracleBit (oracleSkip q i)) (x.reg (srcReg rex m)) (x.reg (rmReg rex m))

theorem imul64_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (imul64 rex m) := by
  apply Form.alu_ok (.inl rfl)
  intro _ s h hc lo
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.imul_r_r_step s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) m hm hc lo
  simp only [sc,Operand.read_reg64] at step
  exact step

theorem sub_value {n : Nat} (x y : BitVec n) : (subSpec x y).1 = x - y := rfl

theorem sar_value (old : StatusFlags) (of af : Bool) (c : Nat) (x : Addr) :
    (sarSpec old of af c x).1 = x.sshiftRight c := rfl

theorem imul_value {n : Nat} (u : Nat → Bool) (x y : BitVec n) : (imulSpec u x y).1 = x * y :=
  ofInt_toInt_mul x y

end Kernel.Proofs.Direct.UserMap
