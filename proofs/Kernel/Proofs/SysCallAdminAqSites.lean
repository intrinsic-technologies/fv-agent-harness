import Kernel.Proofs.SysCallAdminSites
import Kernel.Proofs.NicAdminAqSites
import Kernel.Proofs.FlowCertAdminSites

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

slot_rule NicAdmin.Submit.ip209dcb

end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem ip209dc1 : Site 0x209dc1 (Form.read8 1 (.base 7 (.d8 2))) :=
  ⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.read8_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209dd1 : Site 0x209dd1 (Form.imm32 0xb9 1) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209dd6 : Site 0x209dd6 (Form.nop [0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209de0 : Site 0x209de0 (Form.load32 2 (.sib 7 (some 1) 2 .none)) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209def : Site 0x209def (Form.read8 0 (.base 7 (.d8 3))) :=
  ⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.read8_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209df3 : Site 0x209df3 (Form.move32X 0x44 0xe9) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.move32X_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209df6 : Site 0x209df6 (PrepPci.shl32 0xe1 6) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
