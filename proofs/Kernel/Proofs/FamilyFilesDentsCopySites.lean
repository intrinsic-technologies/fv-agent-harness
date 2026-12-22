import Kernel.Proofs.SlotModelForms

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip20459d : Site 0x20459d (Form.shl64 0x48 0xe7 3) :=
  ⟨Form.shl64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.shl64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2045a1 : Site 0x2045a1 (Form.lea 0x4c 7 (.sib 7 (some 7) 3 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2045a5 : Site 0x2045a5 (Form.imm32 0xba 0x629980) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2045aa : Site 0x2045aa (Form.load64 0x48 7 (.base 5 (.d8 0xc8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2045ae : Site 0x2045ae (Form.load64 0x48 6 (.base 5 (.d8 0xc0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2045b2 : Site 0x2045b2 (Form.move 0x4c 0xf9) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2045b5 : Site 0x2045b5 (Form.call 0x15d6) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2045ba : Site 0x2045ba (Form.move 0x48 0xc1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2045bd : Site 0x2045bd (Form.signed32 0x48 0xc0 0xfffffff2) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2045c4 : Site 0x2045c4 (Form.test64 0x48 0xc9) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2045c7 : Site 0x2045c7 (Form.jcc 5 0xb) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2045c9 : Site 0x2045c9 (Form.load64 0x48 0 (.base 5 (.d8 0xd0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2045cd : Site 0x2045cd (Form.store64 0x4c 4 (.base 0 (.d8 0x10))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2045d1 : Site 0x2045d1 (Form.move 0x4c 0xf8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
