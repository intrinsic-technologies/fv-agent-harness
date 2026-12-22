import Kernel.Proofs.PrepMemoryFields
import Kernel.Proofs.PrepMapLift
import Kernel.Proofs.PrepCert
import Kernel.Proofs.UserMapRunRegs

namespace Kernel.Proofs.Direct.PrepMemory
open X86 X86.Helpers X86.Machine X86Proofs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem sub64_prep (rex m : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : PrepCert.Verified (UserMap.sub64 rex m) := by
  apply PrepCert.Form.alu_ok (.inl rfl)
  intro _ _ s h hc lo
  have step := IRQ.Library.X86Proofs.sub_r64_r64_step s h rex m hr hm hc lo
  simp only [Operand.read_reg64] at step
  exact step

theorem ip20aca3 : PrepCert.Site 0x20aca3 (Form.imm32 0xb8 0x20d210) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.imm32_local _ _,
    by decide +kernel,by decide,⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aca8 : PrepCert.Site 0x20aca8 (Form.imm32 0xba 0x803000) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.imm32_local _ _,
    by decide +kernel,by decide,⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20acb0 : PrepCert.Site 0x20acb0 (Form.imm32 0xbf 0x20d210) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.imm32_local _ _,
    by decide +kernel,by decide,⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20acbc : PrepCert.Site 0x20acbc (Form.imm32 0xbf 0x804000) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.imm32_local _ _,
    by decide +kernel,by decide,⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20acc1 : PrepCert.Site 0x20acc1 (Form.imm32 0xba 0xfc000) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.imm32_local _ _,
    by decide +kernel,by decide,⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20acd3 : PrepCert.Site 0x20acd3 (Form.imm32 0xba 0x200000) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.imm32_local _ _,
    by decide +kernel,by decide,⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ad00 : PrepCert.Site 0x20ad00 (Form.imm32 0xba 0x500000) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.imm32_local _ _,
    by decide +kernel,by decide,⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20acb5 : PrepCert.Site 0x20acb5 (Form.xor32 0xf6) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
    PrepCert.Form.xor32_local _,
    by decide +kernel,by decide,⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20acc6 : PrepCert.Site 0x20acc6 (Form.xor32 0xf6) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
    PrepCert.Form.xor32_local _,
    by decide +kernel,by decide,⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20acde : PrepCert.Site 0x20acde (Form.xor32 0xf6) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
    PrepCert.Form.xor32_local _,
    by decide +kernel,by decide,⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20acef : PrepCert.Site 0x20acef (Form.xor32 0xf6) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
    PrepCert.Form.xor32_local _,
    by decide +kernel,by decide,⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ad0b : PrepCert.Site 0x20ad0b (Form.xor32 0xf6) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
    PrepCert.Form.xor32_local _,
    by decide +kernel,by decide,⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20acdb : PrepCert.Site 0x20acdb (Form.move 0x48 0xdf) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.move_local _ _,
    by decide +kernel,by decide,⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20acec : PrepCert.Site 0x20acec (Form.move 0x4c 0xef) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.move_local _ _,
    by decide +kernel,by decide,⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20acf1 : PrepCert.Site 0x20acf1 (Form.move 0x4c 0xe2) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.move_local _ _,
    by decide +kernel,by decide,⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ad08 : PrepCert.Site 0x20ad08 (Form.move 0x4c 0xff) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.move_local _ _,
    by decide +kernel,by decide,⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20acad : PrepCert.Site 0x20acad (UserMap.sub64 0x48 0xc2) :=
  ⟨sub64_prep _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20accd : PrepCert.Site 0x20accd (Form.imm32X 0x41 0xbc 0x200000) :=
  ⟨PrepCert.Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨6,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20acd8 : PrepCert.Site 0x20acd8 (PrepMap.sub32X 0x44 0xfa) :=
  ⟨PrepMap.sub32X_prep _ _ (by unfold RexNoWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ace5 : PrepCert.Site 0x20ace5 (PrepMap.sub32X 0x45 0xec) :=
  ⟨PrepMap.sub32X_prep _ _ (by unfold RexNoWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ad05 : PrepCert.Site 0x20ad05 (PrepMap.sub32X 0x44 0xf2) :=
  ⟨PrepMap.sub32X_prep _ _ (by unfold RexNoWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ace8 : PrepCert.Site 0x20ace8 (PrepCert.Form.load64 0x4c 5 (.base 5 (.d8 0xd0))) :=
  ⟨PrepCert.Form.load64_ok _ _ _ (by unfold RexWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load64_local _ _ _,
    by decide +kernel,by decide,⟨4,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20acf9 : PrepCert.Site 0x20acf9 (PrepMap.lea32X 0x45 7 (.base 14 (.d32 0xd00000))) :=
  ⟨PrepMap.lea32X_prep _ _ _ (by unfold RexNoWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨7,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

end Kernel.Proofs.Direct.PrepMemory
