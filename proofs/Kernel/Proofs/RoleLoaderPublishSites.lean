import Kernel.Proofs.DirectExtra

namespace Kernel.Proofs.Direct.RoleLoader
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip200e1d : Site 0x200e1d (Form.storeImm32 0x41 (.base 15 (.d32 0x20d4c0)) 1) :=
  ⟨Form.storeImm32_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm32_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200e37 : Site 0x200e37 (Form.store32X 0x41 0 (.base 15 (.d32 0x20d4c4))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200e3e : Site 0x200e3e (Form.store32X 0x45 5 (.base 15 (.d32 0x20d4cc))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200e45 : Site 0x200e45 (Form.store32X 0x45 4 (.base 15 (.d32 0x20d4d0))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200e4c : Site 0x200e4c (Form.load32 0 (.base 5 (.d8 0xd4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200e4f : Site 0x200e4f (Form.store32X 0x41 0 (.base 15 (.d32 0x20d4d4))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200e56 : Site 0x200e56 (Form.load32 0 (.base 5 (.d8 0xd0))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200e59 : Site 0x200e59 (Form.store32X 0x41 0 (.base 15 (.d32 0x20d4d8))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200e63 : Site 0x200e63 (Form.call 0x4248) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip200e68 : Site 0x200e68 (Form.store64 0x49 0 (.base 15 (.d32 0x20d4e8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200e75 : Site 0x200e75 (Form.storeImm32 0x41 (.base 15 (.d32 0x20d4e4)) 0) :=
  ⟨Form.storeImm32_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm32_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200e80 : Site 0x200e80 (Form.imm32 0xbe 0x20c040) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200e85 : Site 0x200e85 (Form.imm32 0xba 0x200) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200e8a : Site 0x200e8a (Form.move 0x48 0xdf) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200e8d : Site 0x200e8d (Form.add8 0x48 0xc4 8) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

macro "loader_root_call " "[" args:term,* "]" : tactic => `(tactic|
  (direct_call ip200e63 to 0x2050b0 return 0x200e68
   · direct_guard [$args,*]))

end Kernel.Proofs.Direct.RoleLoader
