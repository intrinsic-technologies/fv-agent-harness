import Kernel.Proofs.ImmediateFamilyExtra
import Kernel.Proofs.BranchNear
import Kernel.Proofs.GprFamilyRegs
import Kernel.Proofs.ImmediateFamilyVerified

namespace Kernel.Proofs.Direct.NicExec.Features
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem ip209b05 : Site 0x209b05 (Form.xor32X 0x45 0xf6) :=
  ⟨Form.xor32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.xor32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209b08 : Site 0x209b08 (Form.test32 0xc0) :=
  ⟨Form.test32_ok _ rfl, Form.test32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209b0a : Site 0x209b0a (Form.jcc32 4 0x109) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209b10 : Site 0x209b10 (Form.load32 1 (.base 5 (.d32 0xfffffee8))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209b16 : Site 0x209b16 (Form.move32 0xc8) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209b18 : Site 0x209b18 (Form.imm83 .band .legacy 0xe0 0x1f) :=
  ⟨Form.imm83_ok _ _ _ _ (by decide) (by decide) (by decide), Form.imm83_local _ _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209b1b : Site 0x209b1b (Form.store32 0 (.rip 0x420ecb)) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209b21 : Site 0x209b21 (Form.testF6 .legacy 0xc1 1) :=
  ⟨Form.testF6_ok _ _ _ (by decide) (by decide) (by decide), Form.testF6_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209b24 : Site 0x209b24 (Form.jcc32 4 0xef) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209b96 : Site 0x209b96 (Form.test32 0xc0) :=
  ⟨Form.test32_ok _ rfl, Form.test32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209b98 : Site 0x209b98 (Form.jcc 4 0x7f) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.NicExec.Features
