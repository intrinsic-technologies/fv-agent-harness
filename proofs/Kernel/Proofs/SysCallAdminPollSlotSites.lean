import Kernel.Proofs.SysCallAdminPollSites
import Kernel.Proofs.SysCallTxCompleteSites
import Kernel.Proofs.FamilyWait4Slot
import Kernel.Proofs.NicAdminGetcwdLoopSites
import Kernel.Proofs.DwordCompareRegsSlot
import Kernel.Proofs.NicAdminStrnlen

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem ip209e28 : Site 0x209e28 (Form.test32X 0x45 0xf6) :=
  ⟨Form.test32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.test32X_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209e3b : Site 0x209e3b (PrepPci.shl32 0xe0 6) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩
theorem ip209e49 : Site 0x209e49 (Form.dec32X 0x41 0xce) :=
  ⟨Form.dec32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl rfl, Form.dec32X_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209e58 : Site 0x209e58 (PrepMap.cmpReg32 0xc3) :=
  ⟨PrepMap.cmpReg32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩
theorem ip209e61 : Site 0x209e61 (UserMap.sub64 0x4c 0xe8) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩
theorem ip209e64 : Site 0x209e64 (NicAdmin.Probe.budgetSub 0x41 0xee 1) :=
  ⟨SlotModel.NicAdmin.Probe.budgetSub_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩
theorem ip209e68 : Site 0x209e68 (Form.setByte 2 0xc1) :=
  ⟨Form.setByte_ok _ _ rfl (by decide), Form.setByte_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209e74 : Site 0x209e74 (Form.test8 0xc9) :=
  ⟨Form.test8_ok _ rfl, Form.test8_local _, by decide +kernel, by intro s t; rfl⟩
theorem ip209e84 : Site 0x209e84 (PrepPci.shl32 0xe0 6) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩
theorem ip209eff : Site 0x209eff (ProcRecovery.Magic.cmpByte (.base 6 (.d8 2)) 0) :=
  ⟨ProcRecovery.Magic.cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    ProcRecovery.Magic.cmpByte_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209f18 : Site 0x209f18 (Form.add8 0x48 0xc4 0x18) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209f1c : Site 0x209f1c (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩
theorem ip209f1d : Site 0x209f1d (Form.popX 0x41 0x5c) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209f1f : Site 0x209f1f (Form.popX 0x41 0x5d) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209f21 : Site 0x209f21 (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209f23 : Site 0x209f23 (Form.popX 0x41 0x5f) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209f25 : Site 0x209f25 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩
theorem ip209f26 : Site 0x209f26 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
