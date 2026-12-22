import Kernel.Proofs.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem ip20710d : Site 0x20710d (Form.orImm8 0x49 0xcb 2) :=
  ⟨Form.orImm8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207111 : Site 0x207111 (Form.load64 0x4c 7 (.sib 4 none 0 .none)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207115 : Site 0x207115 (Form.load64 0x4c 6 (.sib 4 none 0 (.d8 8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20711a : Site 0x20711a (Form.load64 0x4c 5 (.sib 4 none 0 (.d8 0x10))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20711f : Site 0x20711f (Form.load64 0x4c 4 (.sib 4 none 0 (.d8 0x18))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207124 : Site 0x207124 (Form.load64 0x4c 2 (.sib 4 none 0 (.d8 0x28))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207129 : Site 0x207129 (Form.load64 0x4c 1 (.sib 4 none 0 (.d8 0x30))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20712e : Site 0x20712e (Form.load64 0x4c 0 (.sib 4 none 0 (.d8 0x38))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207133 : Site 0x207133 (Form.load64 0x48 5 (.sib 4 none 0 (.d8 0x40))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207138 : Site 0x207138 (Form.load64 0x48 7 (.sib 4 none 0 (.d8 0x48))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20713d : Site 0x20713d (Form.load64 0x48 6 (.sib 4 none 0 (.d8 0x50))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207142 : Site 0x207142 (Form.load64 0x48 2 (.sib 4 none 0 (.d8 0x58))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207147 : Site 0x207147 (Form.load64 0x48 3 (.sib 4 none 0 (.d8 0x68))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20714c : Site 0x20714c (Form.load64 0x48 0 (.sib 4 none 0 (.d8 0x70))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207151 : Site 0x207151 (Form.load64 0x48 4 (.sib 4 none 0 (.d32 0xa0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
