import Kernel.Proofs.NicAdminProbeSites
import Kernel.Proofs.GprFamilyRegs
import Kernel.Proofs.ImmediateFamilyVerified

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem ip209d81 : Site 0x209d81 (Form.move32X 0x41 0xce) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,Form.move32X_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209d84 : Site 0x209d84 (Form.move 0x49 0xd7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,Form.move_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209d87 : Site 0x209d87 (Form.move 0x49 0xf4) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,Form.move_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209d8a : Site 0x209d8a (Form.imm32 0xbe 0x1601000) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209d8f : Site 0x209d8f (FsRecovery.Form16.read16 0 (.rip 0x420c4a)) :=
  ⟨FsRecovery.Form16.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Form16.read16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209d96 : Site 0x209d96 (Form.move32X 0x41 0xc5) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,Form.move32X_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209d99 : Site 0x209d99 (Form.imm83 .band (.rex 0x41) 0xe5 0x1f) :=
  ⟨Form.imm83_ok _ _ _ _ (by decide) (by decide) (by decide),Form.imm83_local _ _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209d9d : Site 0x209d9d (Form.xor32 0xdb) :=
  ⟨Form.xor32_ok _ rfl,Form.xor32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip209da1 : Site 0x209da1 (Form.setByte 4 0xc3) :=
  ⟨Form.setByte_ok _ _ rfl (by decide),Form.setByte_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209da4 : Site 0x209da4 (store16X 0x44 5 (.base 7 .none)) :=
  ⟨store16X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209da8 : Site 0x209da8 (Form.read8 0 (.base 7 (.d8 3))) :=
  ⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,Form.read8_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209dae : Site 0x209dae (Form.add32 0xd8) :=
  ⟨Form.add32_ok _ rfl,Form.add32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip209db0 : Site 0x209db0 (Form.store8 0 (.base 7 (.d8 3))) :=
  ⟨Form.store8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl (by decide),
    Form.store8_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209db3 : Site 0x209db3 (Form.move32X 0x44 0xe8) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,Form.move32X_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209db6 : Site 0x209db6 (PrepPci.shl32 0xe0 6) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.NicAdmin.Submit
