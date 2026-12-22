import Kernel.Proofs.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem ip208280 : Site 0x208280 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip208281 : Site 0x208281 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208284 : Site 0x208284 (Form.load64 0x4c 0 (.base 7 (.d32 0x270))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20828b : Site 0x20828b (Form.signed32 0x48 0xc0 0xffffffda) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208292 : Site 0x208292 (Form.compare8 0x49 0xf8 0x24) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208296 : Site 0x208296 (Form.jcc 6 2) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208298 : Site 0x208298 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip208299 : Site 0x208299 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip20829a : Site 0x20829a (Form.load64 0x48 6 (.base 7 (.d32 0x248))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2082a1 : Site 0x2082a1 (Form.load64 0x48 2 (.base 7 (.d32 0x250))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2082a8 : Site 0x2082a8 (Form.load64 0x48 1 (.base 7 (.d32 0x258))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2082af : Site 0x2082af (Form.compare8 0x49 0xf8 0x11) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2082b3 : Site 0x2082b3 (Form.jcc 7 0x25) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2082b5 : Site 0x2082b5 (Form.compare8 0x49 0xf8 8) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2082b9 : Site 0x2082b9 (Form.jcc 7 0x45) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2082bb : Site 0x2082bb (Form.compare8 0x49 0xf8 3) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2082bf : Site 0x2082bf (Form.jcc 7 0x7f) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2082c1 : Site 0x2082c1 (Form.compare8 0x49 0xf8 1) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2082c5 : Site 0x2082c5 (Form.jcc32 7 0xdd) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2082cb : Site 0x2082cb (Form.test64 0x4d 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2082ce : Site 0x2082ce (Form.jcc32 4 0x206) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2082d4 : Site 0x2082d4 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2082d5 : Site 0x2082d5 (Form.jmp32 0xffffa446) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2082da : Site 0x2082da (Form.compare8 0x49 0xf8 0x1a) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2082de : Site 0x2082de (Form.jcc 7 0x40) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2082e0 : Site 0x2082e0 (Form.compare8 0x49 0xf8 0x15) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2082e4 : Site 0x2082e4 (Form.jcc 7 0x74) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2082e6 : Site 0x2082e6 (Form.compare8 0x49 0xf8 0x13) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
