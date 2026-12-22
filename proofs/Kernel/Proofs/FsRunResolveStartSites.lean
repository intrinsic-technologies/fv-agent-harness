import Kernel.Proofs.FsRecoverySlotInodeForms
import Kernel.Proofs.FsRecoverySlotForms
import Kernel.Proofs.PrepCopyPipeForms
import Kernel.Proofs.ScheduleRunMode
import Kernel.Proofs.NetRunLegacy

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip203f4a : Site 0x203f4a (PrepCopyPipe.read8X 0x41 0 (.sib 12 none 0 .none)) :=
  ⟨PrepCopyPipe.read8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, PrepCopyPipe.read8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203f4f : Site 0x203f4f (Direct.PrepMap.test32 0xc0) :=
  ⟨PrepMap.test32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203f51 : Site 0x203f51 (Form.jcc32 4 0x2e1) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203f57 : Site 0x203f57 (Direct.PrepCert.Form.xor32X 0x45 0xc0) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203f5a : Site 0x203f5a (Form.cmp32 0xf8 0x2f) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203f5d : Site 0x203f5d (Form.jcc 4 0xb) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203f5f : Site 0x203f5f (Form.load64 0x48 0 (.base 5 (.d8 0xb0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203f63 : Site 0x203f63 (Direct.RandomRun.load32X 0x44 0 (.base 0 (.d32 0x2d4))) :=
  ⟨RandomRun.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Direct.RandomRun.load32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203f6a : Site 0x203f6a (Form.legacyStoreImm8 (.base 3 .none) 0) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203f6d : Site 0x203f6d (Direct.PrepCert.Form.xor32X 0x45 0xed) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203f70 : Site 0x203f70 (Form.store64 0x4c 6 (.base 5 (.d8 0xc0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203f74 : Site 0x203f74 (Form.store64 0x4c 7 (.base 5 (.d8 0xc8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203f78 : Site 0x203f78 (Form.store64 0x48 3 (.base 5 (.d8 0xa8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203f7c : Site 0x203f7c (Form.jmp8 0x1b) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204238 : Site 0x204238 (Form.signed32 0x48 0xc0 0xfffffffe) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
