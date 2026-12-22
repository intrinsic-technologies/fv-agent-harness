import Kernel.Proofs.ImmediateFamilyVerified

namespace Kernel.Proofs.Direct.FlowCert
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip209f30 : Site 0x209f30 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209f31 : Site 0x209f31 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209f34 : Site 0x209f34 (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209f36 : Site 0x209f36 (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209f37 : Site 0x209f37 (Form.imm81 .sub (.wide 0x48) 0xec 0x80) :=
  ⟨Form.imm81_ok _ _ _ _ (by decide) (by decide) (by decide), Form.imm81_local _ _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209f3e : Site 0x209f3e (Form.move 0x48 0xf3) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209f41 : Site 0x209f41 (Form.move 0x49 0xfe) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209f44 : Site 0x209f44 (Form.imm32 0xba 0xb2d05e00) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209f49 : Site 0x209f49 (Form.imm32 0xb9 0x17d78400) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209f4e : Site 0x209f4e (Form.call 0xfffffe1d) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.FlowCert
