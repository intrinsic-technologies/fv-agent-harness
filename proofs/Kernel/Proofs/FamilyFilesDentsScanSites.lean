import Kernel.Proofs.FamilyPathsMkdirSites

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

theorem ip204450 : Site 0x204450 (Form.load64 0x48 7 (.base 5 (.d8 0xb0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.load64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip204454 : Site 0x204454 (Form.inc64 0x48 0xc7) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204457 : Site 0x204457 (Direct.PrepCert.Form.cmp32X 0x41 0xff 0xff) :=
  ⟨PrepCert.Form.cmp32X_bus _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20445b : Site 0x20445b (Form.jcc32 4 0x13c) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204461 : Site 0x204461 (Form.cmpRegMem64 0x48 7 (.base 5 (.d8 0xb8))) :=
  ⟨Form.cmpRegMem64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpRegMem64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204465 : Site 0x204465 (Form.jcc32 3 0x132) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20446b : Site 0x20446b (Form.imm32X 0x41 0xbf 0xffffffff) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204471 : Site 0x204471 (Form.signed32 0x48 0xc0 0xffdfb868) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204478 : Site 0x204478 (Form.imm32 0xb9 1) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20447d : Site 0x20447d (Form.jmp8 0x1b) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20447f : Site 0x20447f (Form.move32X 0x41 0xcf) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.move32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204482 : Site 0x204482 (Form.nop [0x66,0x66,0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204490 : Site 0x204490 (Form.inc32 0xc1) :=
  ⟨Form.inc32_ok _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip204492 : Site 0x204492 (Direct.UserCopy.Leaf.addRax 0x48 0x2068) :=
  ⟨UserCopy.Leaf.addRax_ok _ _ (by unfold RexWPrefix; decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip204498 : Site 0x204498 (Form.jcc 4 0x46) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20449a : Site 0x20449a (Form.load64 0x48 2 (.base 0 (.d32 0x4292e0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.load64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2044a1 : Site 0x2044a1 (Form.test64 0x48 0xd2) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2044a4 : Site 0x2044a4 (Form.jcc 4 0xea) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2044a6 : Site 0x2044a6 (Form.cmpMem32Imm8 (.base 0 (.d32 0x4292fc)) 0) :=
  ⟨Form.cmpMem32Imm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem32Imm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2044ad : Site 0x2044ad (Form.jcc 4 0xe1) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2044af : Site 0x2044af (Form.cmpMem32RegX 0x44 6 (.base 0 (.d32 0x4292f8))) :=
  ⟨Form.cmpMem32RegX_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem32RegX_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2044b6 : Site 0x2044b6 (Form.jcc 5 0xd8) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2044b8 : Site 0x2044b8 (Form.cmp64 0x4c 0xe2) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2044bb : Site 0x2044bb (Form.jcc 6 0xd3) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2044bd : Site 0x2044bd (Direct.PrepCert.Form.cmp32X 0x41 0xff 0xff) :=
  ⟨PrepCert.Form.cmp32X_bus _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2044c1 : Site 0x2044c1 (Form.jcc 4 0xbc) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2044c3 : Site 0x2044c3 (Form.move32X 0x44 0xfe) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.move32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2044c6 : Site 0x2044c6 (Form.mulImm32 0x48 0xf6 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2044cd : Site 0x2044cd (Form.cmpRegMem64 0x48 2 (.base 6 (.d32 0x222ae0))) :=
  ⟨Form.cmpRegMem64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpRegMem64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2044d4 : Site 0x2044d4 (Form.jcc 2 0xa9) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2044d6 : Site 0x2044d6 (Form.jmp8 0xb8) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2044e0 : Site 0x2044e0 (Direct.PrepCert.Form.cmp32X 0x41 0xff 0xff) :=
  ⟨PrepCert.Form.cmp32X_bus _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2044e4 : Site 0x2044e4 (Form.jcc32 4 0xffffff6d) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
