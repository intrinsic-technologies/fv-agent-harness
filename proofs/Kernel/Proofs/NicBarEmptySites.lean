import Kernel.Proofs.NicBarHeaderSites
import Kernel.Proofs.BranchNear

namespace Kernel.Proofs.Direct.NicBar.Empty
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip2093e8 : Site 0x2093e8 (Form.move32 0xc1) :=
  ⟨Form.move32_ok _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip2093ea : Site 0x2093ea (PrepMap.and32Imm8 0xe1 15) :=
  ⟨PrepMap.and32Imm8_ok _ _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip2093ed : Site 0x2093ed (PrepPci.shl32 0xe1 6) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip2093f6 : Site 0x2093f6 (PrepMap.and32Imm8 0xe1 1) :=
  ⟨PrepMap.and32Imm8_ok _ _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip2093f9 : Site 0x2093f9 (FsRecovery.Inode.shr32 0xe8 4) :=
  ⟨FsRecovery.Inode.shr32_ok _ _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip2093fc : Site 0x2093fc (PrepMap.and32Imm8 0xe0 1) :=
  ⟨PrepMap.and32Imm8_ok _ _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip2093ff : Site 0x2093ff (PrepMap.cmpReg32 0xc8) :=
  ⟨PrepMap.cmpReg32_ok _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip209401 : Site 0x209401 (Form.jcc32 5 0xfffffac9) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.NicBar.Empty
