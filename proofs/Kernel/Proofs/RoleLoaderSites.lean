import Kernel.Proofs.DirectWide

namespace Kernel.Proofs.Direct.RoleLoader
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip2017ca : Site 0x2017ca (Form.store64 0x4c 6 (.base 3 (.d32 0x288))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2017d1 : Site 0x2017d1 (Form.load64 0x48 0 (.base 5 (.d8 0xd0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2017d5 : Site 0x2017d5 (Form.store64 0x48 0 (.base 3 (.d32 0x2a0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2017dc : Site 0x2017dc (Form.storeImm 0x48 (.base 3 (.d32 0x290)) 0x2b) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2017e7 : Site 0x2017e7 (Form.storeImm 0x48 (.base 3 (.d32 0x2a8)) 0x23) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2017f2 : Site 0x2017f2 (Form.storeImm 0x48 (.base 3 (.d32 0x298)) 2) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2017fd : Site 0x2017fd (Form.storeImm 0x48 (.base 3 (.d32 0x2e0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201808 : Site 0x201808 (Form.imm32 0xbe 0x20c040) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20180d : Site 0x20180d (Form.imm32 0xba 0x200) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201812 : Site 0x201812 (Form.move 0x48 0xdf) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201815 : Site 0x201815 (Form.call 0x5646) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20185a : Site 0x20185a (Form.load64 0x49 0 (.base 15 (.d8 8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20185e : Site 0x20185e (Form.store64 0x48 0 (.base 3 (.d32 0x2e8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201865 : Site 0x201865 (Form.store64 0x48 0 (.base 3 (.d32 0x2f0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.RoleLoader
