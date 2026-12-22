import Kernel.Proofs.GprFamilyRegs
import Kernel.Proofs.MemCmpFamily
import Kernel.Proofs.BranchJump

namespace Kernel.Proofs.Direct.FlowCert
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip209f53 : Site 0x209f53 (Form.test32 0xc0) :=
  ⟨Form.test32_ok _ rfl, Form.test32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209f55 : Site 0x209f55 (Form.jcc 4 0x28) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209f57 : Site 0x209f57 (Form.cmpMem8Imm8X 0x41 (.base 14 (.d8 2)) 3) :=
  ⟨Form.cmpMem8Imm8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem8Imm8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209f5c : Site 0x209f5c (Form.jcc 5 0x19) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209f5e : Site 0x209f5e (Form.cmpMem32Imm8 (.base 3 (.d8 0x10)) 0) :=
  ⟨Form.cmpMem32Imm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem32Imm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209f62 : Site 0x209f62 (Form.jcc 5 0x1b) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209f64 : Site 0x209f64 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209f66 : Site 0x209f66 (Form.cmpMem8Imm8X 0x41 (.base 14 (.d8 5)) 4) :=
  ⟨Form.cmpMem8Imm8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem8Imm8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209f6b : Site 0x209f6b (Form.setByte 4 0xc0) :=
  ⟨Form.setByte_ok _ _ rfl (by decide), Form.setByte_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209f6e : Site 0x209f6e (Form.cmpMem16Reg 0 (.base 3 (.d8 8))) :=
  Form.CheckedMemCmp.cmpMem16RegSite

theorem ip209f72 : Site 0x209f72 (Form.setByte 4 0xc0) :=
  ⟨Form.setByte_ok _ _ rfl (by decide), Form.setByte_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209f75 : Site 0x209f75 (Form.jmp8 0xa) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.FlowCert
