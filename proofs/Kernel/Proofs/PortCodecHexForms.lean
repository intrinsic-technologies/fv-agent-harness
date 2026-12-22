import Kernel.Proofs.PrepParamsRules

namespace Kernel.Proofs.Direct.Console.Hex
open X86 X86.Machine X86Proofs Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def extendByteX (rex m : UInt8) : Form :=
  Form.assign [rex,0x0f,0xb6,m] (srcReg rex m) fun x =>
    ((x.reg (rmReg rex m)).setWidth 8).setWidth 32

theorem extendByteX_ok (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (extendByteX rex m) := by
  apply Form.assign_ok (.inr rfl)
  intro _ s h code low
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.movzx_r_r8_step s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp) 32 (.inr rfl)
    (by rw [sc]; exact hr.operand_size s.DS) (by rw [sc]; rfl) (by rw [sc]; rfl)
    m hm (by rw [sc]; exact .inl rfl) code low
  simp only [sc] at step
  exact step

end Kernel.Proofs.Direct.Console.Hex
