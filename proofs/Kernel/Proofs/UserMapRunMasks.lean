import Kernel.Proofs.DirectRegs
import X86Proofs.Instructions.And.Generated.RR.Step
import X86Proofs.Instructions.Test.Generated.Imm32.Step

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

irq_rule X86Proofs.and_r64_r64_step
irq_rule X86Proofs.test_r32_imm32_step

def and64 (rex m : UInt8) : Form :=
  Form.alu [rex,0x21,m] (rmReg rex m) 1 fun x q =>
    andSpec (oracleBit q) (x.reg (rmReg rex m)) (x.reg (srcReg rex m))

theorem and64_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (and64 rex m) := by
  apply Form.alu_ok (.inl rfl)
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.and_r64_r64_step s h rex m hr hm hc lo
  simp only [Operand.read_reg64] at step
  exact step

theorem and_value {n} (af : Bool) (x y : BitVec n) : (andSpec af x y).1 = x &&& y := rfl

def test32Imm32 (m : UInt8) (v : BitVec 32) : Form :=
  Form.flagOp (0xf7 :: m :: immBytes 32 v) 1 fun x q =>
    testSpec (oracleBit q) ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32) (v.signExtend 32)

theorem test32Imm32_ok (m : UInt8) (v : BitVec 32)
    (hm : modrmMod m = 3) (hu : modrmReg m = 0) : Verified (test32Imm32 m v) := by
  apply Form.flagOp_ok
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.test_r32_imm32_step s h m v hm hu hc lo

theorem ip207c0a : Site 0x207c0a (and64 0x48 0xf8) :=
  ⟨and64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207cbd : Site 0x207cbd (test32Imm32 0xc7 0x1ff000) :=
  ⟨test32Imm32_ok _ _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip207ccf : Site 0x207ccf (and64 0x4c 0xc7) :=
  ⟨and64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.UserMap
