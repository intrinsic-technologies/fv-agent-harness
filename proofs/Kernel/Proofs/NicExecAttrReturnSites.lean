import Kernel.Proofs.BranchNear
import Kernel.Proofs.GprFamilyRegs

namespace Kernel.Proofs.Direct.NicExec.AttrReturn
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem ip2099ae : Site 0x2099ae (Form.xor32X 0x45 0xf6) :=
  ⟨Form.xor32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.xor32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2099b1 : Site 0x2099b1 (Form.test32 0xc0) :=
  ⟨Form.test32_ok _ rfl, Form.test32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2099b3 : Site 0x2099b3 (Form.jcc32 4 0x260) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2099b9 : Site 0x2099b9 (Form.imm32 0xba 0xb2d05e00) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2099be : Site 0x2099be (Form.move 0x4c 0xff) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2099c1 : Site 0x2099c1 (Form.move 0x48 0xde) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2099c4 : Site 0x2099c4 (Form.imm32 0xb9 0x17d78400) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2099c9 : Site 0x2099c9 (Form.call 0x3a2) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209c16 : Site 0x209c16 (Form.move32X 0x41 0xc6) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.move32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209c19 : Site 0x209c19 (Form.move32X 0x44 0xf0) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.move32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209c1c : Site 0x209c1c (Form.addImm32 0x48 0xc4 0x100) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209c23 : Site 0x209c23 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209c24 : Site 0x209c24 (Form.popX 0x41 0x5c) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209c26 : Site 0x209c26 (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209c28 : Site 0x209c28 (Form.popX 0x41 0x5f) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209c2a : Site 0x209c2a (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209c2b : Site 0x209c2b (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.NicExec.AttrReturn
