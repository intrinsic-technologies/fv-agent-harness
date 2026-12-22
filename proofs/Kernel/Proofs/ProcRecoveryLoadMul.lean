import Kernel.Proofs.Loop
import Kernel.Proofs.ProcRecoveryCountForms
import Kernel.Proofs.UserMapRunRegs

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Helpers X86.Machine X86Proofs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def imul32Imm8 (m : UInt8) (v : BitVec 8) : Form :=
  Form.alu (0x6b :: m :: immBytes 8 v) (gprNumber 0 0 (modrmReg m)) 4 fun x q =>
    imulSpec (fun i => oracleBit (oracleSkip q i))
      ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32) (v.signExtend 32)

theorem imul32Imm8_ok (m : UInt8) (v : BitVec 8)
    (hm : modrmMod m = 3) : Verified (imul32Imm8 m v) := by
  apply Form.aluInput_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.imul_r_r_imm8_step s h [] (by simp) (by simp)
    32 (.inr rfl) (legacyContext_operand_size s.DS) rfl rfl m hm v hc lo

theorem rowOffset {i : Nat} (hi : i < 16) :
    ((bump i).setWidth 32 * 56#32).setWidth 64 = bump (56*i) := by
  apply BitVec.eq_of_toNat_eq
  have small : (bump i).toNat = i := addr_nat (by omega)
  have large : (bump (56*i)).toNat = 56*i := addr_nat (by omega)
  simp only [BitVec.toNat_setWidth,BitVec.toNat_mul,BitVec.reduceToNat,small,large]
  rw [Nat.mod_eq_of_lt (show i < 2^32 by omega),
    Nat.mod_eq_of_lt (show i*56 < 2^32 by omega),
    Nat.mod_eq_of_lt (show i*56 < 2^64 by omega),Nat.mul_comm i]

end Kernel.Proofs.Direct.ProcRecovery.Load
