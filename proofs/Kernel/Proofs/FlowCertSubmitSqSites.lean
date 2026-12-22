import Kernel.Proofs.GprFamilyRegs
import Kernel.Proofs.BranchJump
import Kernel.Proofs.ImmediateFamilyVerified
import Kernel.Proofs.MemCmpFamilyBase
import Kernel.Proofs.ReadFamilyWord

namespace Kernel.Proofs.Direct.FlowCert
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip209f77 : Site 0x209f77 (Form.read16 0 (.base 3 (.d8 8))) :=
  ⟨Form.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.read16_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209f7b : Site 0x209f7b (Form.test32 0xc0) :=
  ⟨Form.test32_ok _ rfl, Form.test32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209f7d : Site 0x209f7d (Form.jcc 4 0x11) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209f90 : Site 0x209f90 (Form.cmpMem8Imm8X 0x41 (.base 14 (.d8 4)) 0x20) :=
  ⟨Form.cmpMem8Imm8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem8Imm8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209f95 : Site 0x209f95 (Form.load32 1 (.base 3 (.d8 0xc))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209f98 : Site 0x209f98 (Form.jcc 5 0xb) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209f9a : Site 0x209f9a (Form.imm81 .cmp .legacy 0xf9 0x1040) :=
  ⟨Form.imm81_ok _ _ _ _ (by decide) (by decide) (by decide), Form.imm81_local _ _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209fa0 : Site 0x209fa0 (Form.setByte 4 0xc0) :=
  ⟨Form.setByte_ok _ _ rfl (by decide), Form.setByte_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209fa3 : Site 0x209fa3 (Form.jmp8 0xdc) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209fa5 : Site 0x209fa5 (Form.imm81 .cmp .legacy 0xf9 0x1044) :=
  ⟨Form.imm81_ok _ _ _ _ (by decide) (by decide) (by decide), Form.imm81_local _ _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209fab : Site 0x209fab (Form.jcc 5 0xd2) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209fad : Site 0x209fad (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209faf : Site 0x209faf (Form.nop1) :=
  ⟨Form.nop1_ok, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.FlowCert
