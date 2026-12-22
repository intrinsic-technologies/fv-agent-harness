import Kernel.Proofs.ProcRecoveryMagic
import Kernel.Proofs.FsRecoveryForms
import Kernel.Proofs.BranchJump
import Kernel.Proofs.GprFamilyRegs

namespace Kernel.Proofs.Direct.NicAdmin.Check
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem ip209eef : Site 0x209eef (FsRecovery.Form16.read16 0 (.base 6 .none)) :=
  ⟨FsRecovery.Form16.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Form16.read16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209ef2 : Site 0x209ef2 (PrepMap.cmpReg32X 0x41 0xc0) :=
  ⟨PrepMap.cmpReg32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209ef5 : Site 0x209ef5 (Form.jcc 5 0x1f) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209ef7 : Site 0x209ef7 (Form.read8 0 (.base 6 (.d8 3))) :=
  ⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,Form.read8_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209efb : Site 0x209efb (PrepMap.cmpReg32 0xc3) :=
  ⟨PrepMap.cmpReg32_ok _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip209efd : Site 0x209efd (Form.jcc 5 0x17) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209eff : Site 0x209eff (ProcRecovery.Magic.cmpByte (.base 6 (.d8 2)) 0) :=
  ⟨ProcRecovery.Magic.cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    ProcRecovery.Magic.cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209f03 : Site 0x209f03 (Form.imm32 0xb8 0) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209f08 : Site 0x209f08 (Form.jcc 5 0xe) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209f0a : Site 0x209f0a (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl,Form.xor32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip209f11 : Site 0x209f11 (Form.setByte 4 0xc0) :=
  ⟨Form.setByte_ok _ _ rfl (by decide),Form.setByte_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209f14 : Site 0x209f14 (Form.jmp8 2) :=
  ⟨Form.jmp8_ok _,Form.jmp8_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip209f16 : Site 0x209f16 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl,Form.xor32_local _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.NicAdmin.Check
