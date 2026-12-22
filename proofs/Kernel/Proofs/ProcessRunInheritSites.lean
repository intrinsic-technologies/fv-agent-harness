import Kernel.Proofs.DirectExtra

namespace Kernel.Proofs.Direct.ProcessRun
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip2014f0 : Site 0x2014f0 (Form.store32X 0x41 0 (.sib 12 none 0 (.d32 0x20d4c4))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2014f8 : Site 0x2014f8 (Form.load32 0 (.base 3 (.d32 0x2b4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2014fe : Site 0x2014fe (Form.store32X 0x41 0 (.sib 12 none 0 (.d32 0x20d4c8))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201506 : Site 0x201506 (Form.load32 0 (.base 3 (.d32 0x2bc))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20150c : Site 0x20150c (Form.store32X 0x41 0 (.sib 12 none 0 (.d32 0x20d4cc))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201514 : Site 0x201514 (Form.storeImm32 0x41 (.sib 12 none 0 (.d32 0x20d4d0)) 0) :=
  ⟨Form.storeImm32_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm32_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201520 : Site 0x201520 (Form.load32 0 (.base 3 (.d32 0x2c4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201526 : Site 0x201526 (Form.store32X 0x41 0 (.sib 12 none 0 (.d32 0x20d4d4))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20152e : Site 0x20152e (Form.load32 0 (.base 3 (.d32 0x2c8))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201534 : Site 0x201534 (Form.store32X 0x41 0 (.sib 12 none 0 (.d32 0x20d4d8))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.ProcessRun
