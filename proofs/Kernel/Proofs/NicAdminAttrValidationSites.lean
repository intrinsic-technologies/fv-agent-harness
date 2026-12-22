import Kernel.Proofs.GprFamilyRegs
import Kernel.Proofs.NicExecForms
import Kernel.Proofs.FsRecoveryTest
import Kernel.Proofs.RoleLoaderStore
import Kernel.Proofs.BranchNear
import Kernel.Proofs.MemCmpFamilyBase
import Kernel.Proofs.PrepPciRegs
import Kernel.Proofs.ReadFamilyWord

namespace Kernel.Proofs.Direct.NicAdmin.Attr.Validate
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip2099ce : Site 0x2099ce (Form.test32 0xc0) :=
  ⟨Form.test32_ok _ rfl, Form.test32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2099d0 : Site 0x2099d0 (Form.jcc32 4 0x243) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2099dd : Site 0x2099dd (Form.jcc32 2 0x236) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2099e3 : Site 0x2099e3 (Form.cmpMem32Imm8 (.base 3 (.d8 0x18)) 0x30) :=
  ⟨Form.cmpMem32Imm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem32Imm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2099e7 : Site 0x2099e7 (Form.jcc32 5 0x22c) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2099ed : Site 0x2099ed (Form.cmpMem32Imm8 (.base 3 (.d8 0x1c)) 0x40) :=
  ⟨Form.cmpMem32Imm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem32Imm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2099f1 : Site 0x2099f1 (Form.jcc32 5 0x222) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2099f7 : Site 0x2099f7 (Form.load32 0 (.base 3 (.d8 0x10))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209a01 : Site 0x209a01 (Form.jcc32 5 0x212) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209a07 : Site 0x209a07 (Form.signed32 0x48 0xc1 0xfffffffa) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209a0e : Site 0x209a0e (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209a14 : Site 0x209a14 (Form.inc64 0x48 0xc1) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209a17 : Site 0x209a17 (Form.jcc 5 0xf7) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209a19 : Site 0x209a19 (Form.load32 1 (.rip 0x420fbd)) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209a1f : Site 0x209a1f (Form.xor32X 0x45 0xf6) :=
  ⟨Form.xor32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.xor32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209a22 : Site 0x209a22 (Form.cmp32 0xf9 1) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209a25 : Site 0x209a25 (Form.jcc32 5 0x1ee) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209a2b : Site 0x209a2b (Form.test8 0xc0) :=
  ⟨Form.test8_ok _ rfl, Form.test8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209a2d : Site 0x209a2d (Form.jcc32 4 0x1e6) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209a37 : Site 0x209a37 (Form.jcc32 5 0x1dc) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209a3d : Site 0x209a3d (Form.imm32 0xbf 0x62a9c0) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209a42 : Site 0x209a42 (Form.imm32 0xbe 0x20c3c0) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209a47 : Site 0x209a47 (Form.imm32 0xba 6) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209a4c : Site 0x209a4c (Form.call 0xffffd40f) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209a51 : Site 0x209a51 (Form.load64 0x48 0 (.rip 0x2974)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209a58 : Site 0x209a58 (Form.store64 0x48 0 (.rip 0x420f6d)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209a5f : Site 0x209a5f (Form.read16 0 (.rip 0x296e)) :=
  ⟨Form.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.read16_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209a6d : Site 0x209a6d (Form.signed32 0x48 0xc0 0xfffffffa) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209a84 : Site 0x209a84 (Form.legacyStoreImm32 (.rip 0x420f4e) 6) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2099fc : Site 0x2099fc (PrepPci.testEax 0x14005000) :=
  ⟨PrepPci.testEax_ok _,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip209a33 : Site 0x209a33 (FsRecovery.Form16.test8 [] (.base 3 (.d8 0x20)) 1) :=
  ⟨FsRecovery.Form16.test8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Form16.test8_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209a66 : Site 0x209a66 (RoleLoader.store16 0 (.rip 0x420f67)) :=
  ⟨RoleLoader.store16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    RoleLoader.store16_local _ _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.NicAdmin.Attr.Validate
