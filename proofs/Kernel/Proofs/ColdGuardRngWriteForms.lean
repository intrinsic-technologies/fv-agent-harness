import Kernel.Proofs.EntryRestoreNicRules
import Kernel.Proofs.UserAllocRunCompare
import Kernel.Proofs.SlotModel

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

namespace ColdGuardWrite

def bitTest (rex m : UInt8) : Form :=
  Form.flagOp [rex,0x0f,0xa3,m] 4 fun x q =>
    btSpec (fun i => oracleBit (oracleSkip q i)) (StatusFlags.ofRFLAGS x.flags)
      (x.reg (rmReg rex m)) (x.reg (srcReg rex m))

theorem bitTest_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec) (hm : modrmMod m = 3) :
    Verified (bitTest rex m) := by
  apply Form.flagOp_ok
  intro _ s h hc lo
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.bt_r_r_step s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp) 64 (.inl rfl)
    (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) m hm hc lo
  simp only [sc,Operand.read_reg64] at step
  exact step

end ColdGuardWrite

namespace SlotModel
slot_rule ColdGuardWrite.bitTest_ok
slot_rule Form.cmpMem64Imm32_ok
slot_rule Form.cmpRegMem64_ok

end SlotModel
end Kernel.Proofs.Direct
