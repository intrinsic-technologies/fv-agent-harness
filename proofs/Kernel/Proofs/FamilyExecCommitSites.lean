import Kernel.Proofs.ProcessRunSlot
import Kernel.Proofs.GprFamilyRegs
import Kernel.Proofs.FamilyPathsResolveSites

namespace Kernel.Proofs.Direct.ProcessRun
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip201c1e : Site 0x201c1e (Form.move 0x48 0xdf) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201c21 : Site 0x201c21 (Form.call 0x6ea) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201c26 : Site 0x201c26 (Form.lea 0x48 6 (.base 5 (.d8 0xb0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201c2a : Site 0x201c2a (Form.lea 0x48 2 (.base 5 (.d8 0x98))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201c2e : Site 0x201c2e (Form.move 0x48 0xdf) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201c31 : Site 0x201c31 (Form.call 0xfffffa9a) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201c36 : Site 0x201c36 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip201c39 : Site 0x201c39 (Form.jcc 4 0x0d) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201c3b : Site 0x201c3b (Form.move 0x48 0xdf) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201c3e : Site 0x201c3e (Form.imm32 0xbe 9) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201c43 : Site 0x201c43 (Form.call 0xfffff328) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201c48 : Site 0x201c48 (Form.xor32X 0x45 0xff) :=
  ⟨Form.xor32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.xor32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201c4b : Site 0x201c4b (Form.jmp32 0xfffffe7e) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.ProcessRun

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

slot_rule ProcessRun.ip201c1e
slot_rule ProcessRun.ip201c21
slot_rule ProcessRun.ip201c26
slot_rule ProcessRun.ip201c2a
slot_rule ProcessRun.ip201c2e
slot_rule ProcessRun.ip201c31
slot_rule ProcessRun.ip201c36
slot_rule ProcessRun.ip201c39
slot_rule ProcessRun.ip201c3b
slot_rule ProcessRun.ip201c3e
slot_rule ProcessRun.ip201c43
slot_rule ProcessRun.ip201c48
slot_rule ProcessRun.ip201c4b
end Kernel.Proofs.Direct.SlotModel
