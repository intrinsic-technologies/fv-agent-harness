import Kernel.Proofs.Registers
import X86Proofs.Instructions.Sbb.Generated.Imm8.Step
import X86Proofs.Instructions.Sbb.Generated.RR.Step

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

irq_rule X86Proofs.sbb_r32_imm8_step
irq_rule X86Proofs.sbb_r32_imm8_rex_step
irq_rule X86Proofs.sbb_r64_imm8_step
irq_rule X86Proofs.sbb_r32_r32_step
irq_rule X86Proofs.sbb_r64_r64_step

namespace Form

def sbb32Imm8 (m : UInt8) (v : BitVec 8) : Form :=
  alu (0x83 :: m :: immBytes 8 v) (gprNumber 0 0 (modrmRm m)) 0 fun x _ =>
    sbbSpec (StatusFlags.ofRFLAGS x.flags).CF
      ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32) (v.signExtend 32)

theorem sbb32Imm8_ok (m : UInt8) (v : BitVec 8)
    (hm : modrmMod m = 3) (hu : modrmReg m = 3) : Verified (sbb32Imm8 m v) := by
  apply alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.sbb_r32_imm8_step s h m v hm hu hc lo

theorem sbb32Imm8_local (m v) : Local (sbb32Imm8 m v) :=
  local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩)

def sbb64Imm8 (rex m : UInt8) (v : BitVec 8) : Form :=
  alu (rex :: 0x83 :: m :: immBytes 8 v) (rmReg rex m) 0 fun x _ =>
    sbbSpec (StatusFlags.ofRFLAGS x.flags).CF (x.reg (rmReg rex m)) (v.signExtend 64)

theorem sbb64Imm8_ok (rex m : UInt8) (v : BitVec 8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 3) : Verified (sbb64Imm8 rex m v) := by
  apply alu_ok (.inl rfl)
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.sbb_r64_imm8_step s h rex m v hr hm hu hc lo
  simp only [Operand.read_reg64] at step
  exact step

theorem sbb64Imm8_local (rex m v) : Local (sbb64Imm8 rex m v) :=
  local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩)

def sbb32 (m : UInt8) : Form :=
  alu [0x19,m] (gprNumber 0 0 (modrmRm m)) 0 fun x _ =>
    sbbSpec (StatusFlags.ofRFLAGS x.flags).CF
      ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32)
      ((x.reg (gprNumber 0 0 (modrmReg m))).setWidth 32)

theorem sbb32_ok (m : UInt8) (hm : modrmMod m = 3) : Verified (sbb32 m) := by
  apply alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.sbb_r32_r32_step s h m hm hc lo

theorem sbb32_local (m) : Local (sbb32 m) :=
  local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩)

end Form

namespace Borrow

theorem ip208efd : Site 0x208efd (Form.sbb32Imm8 0xd8 0) :=
  ⟨Form.sbb32Imm8_ok _ _ rfl rfl, Form.sbb32Imm8_local _ _, by decide +kernel,
    by intro s t; rfl⟩

theorem ip208c06 : Site 0x208c06 (Form.sbb32 0xc0) :=
  ⟨Form.sbb32_ok _ rfl, Form.sbb32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20876c : Site 0x20876c (Form.sbb64Imm8 0x49 0xdf 0xff) :=
  ⟨Form.sbb64Imm8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.sbb64Imm8_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

end Borrow

end Kernel.Proofs.Direct
