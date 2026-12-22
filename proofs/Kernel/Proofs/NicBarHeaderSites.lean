import Kernel.Proofs.GprFamilyRegs
import Kernel.Proofs.PrepMapExtra
import Kernel.Proofs.FsRecoveryInodeForms

namespace Kernel.Proofs.Direct.NicBar.Header
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip2091e9 : Site 0x2091e9 (Form.move32 0xdf) :=
  ⟨Form.move32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2091eb : Site 0x2091eb (PrepMap.and32Imm8 0xe7 15) :=
  ⟨PrepMap.and32Imm8_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2091ee : Site 0x2091ee (Form.move32 0xfa) :=
  ⟨Form.move32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2091f0 : Site 0x2091f0 (PrepPci.shl32 0xe2 6) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2091f9 : Site 0x2091f9 (Form.move32X 0x44 0xc2) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.move32X_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2091fc : Site 0x2091fc (PrepMap.and32Imm8 0xe2 1) :=
  ⟨PrepMap.and32Imm8_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2091ff : Site 0x2091ff (Form.move32 0xde) :=
  ⟨Form.move32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209201 : Site 0x209201 (FsRecovery.Inode.shr32 0xee 4) :=
  ⟨FsRecovery.Inode.shr32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209204 : Site 0x209204 (PrepMap.and32Imm8 0xe6 1) :=
  ⟨PrepMap.and32Imm8_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209207 : Site 0x209207 (PrepMap.cmpReg32 0xd6) :=
  ⟨PrepMap.cmpReg32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209209 : Site 0x209209 (Form.jcc 5 0x12) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20920b : Site 0x20920b (Form.imm32 0xba 2) :=
  ⟨Form.imm32_ok _ _ (by decide),
    Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209210 : Site 0x209210 (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl,
    Form.xor32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip20921d : Site 0x20921d (Form.move32 0xfa) :=
  ⟨Form.move32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20921f : Site 0x20921f (PrepPci.shl32 0xe2 6) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209331 : Site 0x209331 (Form.move32 0xc7) :=
  ⟨Form.move32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209333 : Site 0x209333 (PrepMap.and32Imm8 0xe7 15) :=
  ⟨PrepMap.and32Imm8_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209336 : Site 0x209336 (Form.move32 0xfa) :=
  ⟨Form.move32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209338 : Site 0x209338 (PrepPci.shl32 0xe2 6) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209341 : Site 0x209341 (Form.move32X 0x44 0xc2) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.move32X_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209344 : Site 0x209344 (PrepMap.and32Imm8 0xe2 1) :=
  ⟨PrepMap.and32Imm8_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209347 : Site 0x209347 (Form.move32 0xc6) :=
  ⟨Form.move32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209349 : Site 0x209349 (FsRecovery.Inode.shr32 0xee 4) :=
  ⟨FsRecovery.Inode.shr32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20934c : Site 0x20934c (PrepMap.and32Imm8 0xe6 1) :=
  ⟨PrepMap.and32Imm8_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20934f : Site 0x20934f (PrepMap.cmpReg32 0xd6) :=
  ⟨PrepMap.cmpReg32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209351 : Site 0x209351 (Form.jcc 5 0x12) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209353 : Site 0x209353 (Form.imm32 0xba 2) :=
  ⟨Form.imm32_ok _ _ (by decide),
    Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209358 : Site 0x209358 (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl,
    Form.xor32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip209365 : Site 0x209365 (Form.move32 0xfa) :=
  ⟨Form.move32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209367 : Site 0x209367 (PrepPci.shl32 0xe2 6) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.NicBar.Header
