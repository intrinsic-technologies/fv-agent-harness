import Kernel.Proofs.SlotModel
import X86Proofs.Instructions.And.Generated.Imm8.Step

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace FaultDispatch

irq_rule X86Proofs.and_r64_imm8_step

def maskVector : Form :=
  Form.alu [0x48,0x83,0xe2,0xfd] 2 1 fun x q =>
    andSpec (oracleBit q) (x.reg 2) ((0xfd#8).signExtend 64)

theorem maskVector_ok : Verified maskVector := by
  apply Form.alu_ok (.inl rfl)
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.and_r64_imm8_step s h 0x48 0xe2 0xfd
    (by unfold RexWPrefix; decide) rfl rfl hc lo
  simp only [Operand.read_reg64] at step
  exact step

end FaultDispatch

namespace SlotModel
slot_rule FaultDispatch.maskVector_ok

namespace FaultDispatch

theorem ip200d20 : Site 0x200d20 Direct.FaultDispatch.maskVector :=
  ⟨maskVector_ok, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip200d00 : Site 0x200d00 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d01 : Site 0x200d01 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d04 : Site 0x200d04 (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d05 : Site 0x200d05 (Form.push 0x50) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d06 : Site 0x200d06 (Form.load32 0 (.rip 0xc4e4)) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d0c : Site 0x200d0c (Form.imm32 0xb9 0xffffffff) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d11 : Site 0x200d11 (Form.cmp64 0x48 0xc8) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip200d14 : Site 0x200d14 (Form.jcc 4 0x75) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d16 : Site 0x200d16 (Form.move 0x48 0xfb) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d19 : Site 0x200d19 (Form.load64 0x48 1 (.base 7 (.d8 0x78))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d1d : Site 0x200d1d (Form.move 0x48 0xca) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d24 : Site 0x200d24 (Form.imm32 0xbe 5) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d29 : Site 0x200d29 (Form.compare8 0x48 0xfa 1) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d2d : Site 0x200d2d (Form.jcc 4 0x3b) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d2f : Site 0x200d2f (Form.compare8 0x48 0xf9 0xf) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d33 : Site 0x200d33 (Form.jcc 0xe 0x19) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d35 : Site 0x200d35 (Form.compare8 0x48 0xf9 0x10) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d39 : Site 0x200d39 (Form.jcc 4 0x2a) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d3b : Site 0x200d3b (Form.compare8 0x48 0xf9 0x13) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d3f : Site 0x200d3f (Form.jcc 4 0x24) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d41 : Site 0x200d41 (Form.compare8 0x48 0xf9 0x11) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d45 : Site 0x200d45 (Form.jcc 5 0x17) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d47 : Site 0x200d47 (Form.imm32 0xbe 7) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d4c : Site 0x200d4c (Form.jmp8 0x1c) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d4e : Site 0x200d4e (Form.test64 0x48 0xc9) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip200d51 : Site 0x200d51 (Form.jcc 4 0x12) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d53 : Site 0x200d53 (Form.imm32 0xbe 4) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d58 : Site 0x200d58 (Form.compare8 0x48 0xf9 6) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d5c : Site 0x200d5c (Form.jcc 4 0xc) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d5e : Site 0x200d5e (Form.imm32 0xbe 0xb) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d63 : Site 0x200d63 (Form.jmp8 5) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d65 : Site 0x200d65 (Form.imm32 0xbe 8) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d6a : Site 0x200d6a (Form.mulImm32 0x48 0xc0 0x390) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip200d71 : Site 0x200d71 (Form.lea 0x48 7 (.base 0 (.d32 0x20d210))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip200d78 : Site 0x200d78 (Form.call 0x1f3) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d7d : Site 0x200d7d (Form.move 0x48 0xdf) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d80 : Site 0x200d80 (Form.add8 0x48 0xc4 8) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d84 : Site 0x200d84 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d85 : Site 0x200d85 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip200d86 : Site 0x200d86 (Form.jmp32 0x11a5) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

end FaultDispatch
end SlotModel
end Kernel.Proofs.Direct
