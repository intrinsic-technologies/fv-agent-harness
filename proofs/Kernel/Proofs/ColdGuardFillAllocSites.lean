import Kernel.Proofs.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem ip20b7d0 : Site 0x20b7d0 (Form.load64 0x48 7 (.base 5 (.d8 0xd0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20b7d4 : Site 0x20b7d4 (Form.move 0x48 0xde) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20b7d7 : Site 0x20b7d7 (Form.call 0xffff9c04) :=
  ⟨Form.call_ok _,
    Form.call_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip20b7dc : Site 0x20b7dc (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20b7df : Site 0x20b7df (Form.jcc32 5 0x289) :=
  ⟨Form.jcc32_ok _ _,
    Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20b7e5 : Site 0x20b7e5 (Form.addImm32 0x48 0xc3 0x1000) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20b7ec : Site 0x20b7ec (Form.cmp64 0x4c 0xeb) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20b7ef : Site 0x20b7ef (Form.jcc 2 0xdf) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20b8b0 : Site 0x20b8b0 (Form.addImm32 0x49 0xc5 0x1000) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20b8b7 : Site 0x20b8b7 (Form.load64 0x48 7 (.base 5 (.d8 0xd0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20b8bb : Site 0x20b8bb (Form.move 0x4c 0xee) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20b8be : Site 0x20b8be (Form.call 0xffff9b1d) :=
  ⟨Form.call_ok _,
    Form.call_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip20b8c3 : Site 0x20b8c3 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20b8c6 : Site 0x20b8c6 (Form.jcc 5 0xc) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20b8c8 : Site 0x20b8c8 (Form.cmp64 0x49 0xdd) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20b8cb : Site 0x20b8cb (Form.jcc 2 0xe3) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.UserAlloc
