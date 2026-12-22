import Kernel.Proofs.FsRecoverySlotInodeForms
import Kernel.Proofs.PrepCopyPipeForms
import Kernel.Proofs.NetRunLegacy

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip203ff0 : Site 0x203ff0 (PrepCopyPipe.read8X 0x43 2 (.sib 12 (some 13) 0 .none)) :=
  ⟨PrepCopyPipe.read8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, PrepCopyPipe.read8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203ff5 : Site 0x203ff5 (Direct.PrepMap.test32 0xd2) :=
  ⟨PrepMap.test32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203ff7 : Site 0x203ff7 (Form.jcc 4 0x37) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203ff9 : Site 0x203ff9 (Form.cmp32 0xfa 0x2f) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203ffc : Site 0x203ffc (Form.jcc 4 0x32) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203ffe : Site 0x203ffe (Form.compare8 0x48 0xf9 0x3c) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204002 : Site 0x204002 (Form.jcc32 4 0xffffff78) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204008 : Site 0x204008 (Form.inc64 0x49 0xc5) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20400b : Site 0x20400b (Form.store8 2 (.sib 3 (some 1) 0 .none)) :=
  ⟨Form.store8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl (by decide), Form.store8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20400e : Site 0x20400e (Form.inc64 0x48 0xc1) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204011 : Site 0x204011 (Form.cmpImm32 0x49 0xfd 0x100) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204018 : Site 0x204018 (Form.jcc 5 0xd6) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204030 : Site 0x204030 (Form.move32 0xc8) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204032 : Site 0x204032 (Form.move32 0xc0) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204034 : Site 0x204034 (Form.legacyStoreImm8 (.sib 3 (some 0) 0 .none) 0) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
