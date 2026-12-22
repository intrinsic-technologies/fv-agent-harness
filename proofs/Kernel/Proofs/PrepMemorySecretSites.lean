import Kernel.Proofs.PrepMemoryForms
import Kernel.Proofs.PrepCert
import Kernel.Proofs.PrepCopyHigh

namespace Kernel.Proofs.Direct.PrepMemory
open X86 X86.Helpers X86.Machine X86Proofs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem ip20abbf : PrepCert.Site 0x20abbf (PrepCert.Form.load32 0 (.base 5 (.d8 0x98))) :=
  ⟨PrepCert.Form.load32_ok _ _
    (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32_local _ _,by decide +kernel,by decide,
    ⟨3,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20abc2 : PrepCert.Site 0x20abc2 (PrepCert.Form.store64 0x48 0 (.base 5 (.d8 0xb0))) :=
  ⟨PrepCert.Form.store64_ok _ _ _ (by unfold RexWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.store64_local _ _ _,by decide +kernel,by decide,
    ⟨4,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20abc6 : PrepCert.Site 0x20abc6 (Form.test64 0x48 0xc0) :=
  ⟨PrepCert.Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20abc9 : PrepCert.Site 0x20abc9 (Form.jcc 4 0x61) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.jcc_local _ _,by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20abcb : PrepCert.Site 0x20abcb (PrepCert.Form.load64 0x48 0 (.rip 0x242e)) :=
  ⟨PrepCert.Form.load64_ok _ _ _ (by unfold RexWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load64_local _ _ _,by decide +kernel,by decide,
    ⟨7,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20abd2 : PrepCert.Site 0x20abd2 (Form.move 0x48 0xc1) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.move_local _ _,by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20abd5 : PrepCert.Site 0x20abd5 (Form.shr64 0x48 0xe9 32) :=
  ⟨PrepCert.Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨4,.bits 2,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20abd9 : PrepCert.Site 0x20abd9 (Form.imm64 0x49 0xbc 0xffff800000000000) :=
  ⟨PrepCert.Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨10,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20abe3 : PrepCert.Site 0x20abe3 (Form.add64 0x49 0xc4) :=
  ⟨PrepCert.Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20abe6 : PrepCert.Site 0x20abe6 (Form.test64 0x48 0xc9) :=
  ⟨PrepCert.Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20abe9 : PrepCert.Site 0x20abe9 (Form.cmov64 0x4c 4 0xe0) :=
  ⟨PrepCert.Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20abed : PrepCert.Site 0x20abed (PrepCert.Form.load32 6 (.base 5 (.d32 0xffffff70))) :=
  ⟨PrepCert.Form.load32_ok _ _
    (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32_local _ _,by decide +kernel,by decide,
    ⟨6,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20abf3 : PrepCert.Site 0x20abf3 (PrepCert.Form.store64 0x48 6 (.base 5 (.d8 0xb8))) :=
  ⟨PrepCert.Form.store64_ok _ _ _ (by unfold RexWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.store64_local _ _ _,by decide +kernel,by decide,
    ⟨4,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20abf7 : PrepCert.Site 0x20abf7 (Form.move 0x4c 0xe7) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.move_local _ _,by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20abfa : PrepCert.Site 0x20abfa (PrepCert.Form.load64 0x4c 5 (.base 5 (.d8 0xb0))) :=
  ⟨PrepCert.Form.load64_ok _ _ _ (by unfold RexWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load64_local _ _ _,by decide +kernel,by decide,
    ⟨4,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20abfe : PrepCert.Site 0x20abfe (Form.move 0x4c 0xea) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.move_local _ _,by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ac06 : PrepCert.Site 0x20ac06 (Form.add64 0x4d 0xec) :=
  ⟨PrepCert.Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ac09 : PrepCert.Site 0x20ac09 (PrepCert.Form.move32X 0x44 0xea) :=
  ⟨PrepCert.Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ac14 : PrepCert.Site 0x20ac14 (Form.move 0x4c 0xe7) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.move_local _ _,by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ac17 : PrepCert.Site 0x20ac17 (Form.xor32 0xf6) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
    PrepCert.Form.xor32_local _,by decide +kernel,by decide,
    ⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ac1e : PrepCert.Site 0x20ac1e (PrepCert.Form.load64 0x48 7 (.base 5 (.d8 0xb8))) :=
  ⟨PrepCert.Form.load64_ok _ _ _ (by unfold RexWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load64_local _ _ _,by decide +kernel,by decide,
    ⟨4,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ac22 : PrepCert.Site 0x20ac22 (Form.xor32 0xf6) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
    PrepCert.Form.xor32_local _,by decide +kernel,by decide,
    ⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ac24 : PrepCert.Site 0x20ac24 (Form.move 0x4c 0xea) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.move_local _ _,by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ac2c : PrepCert.Site 0x20ac2c (Form.imm32 0xbf 0x803000) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.imm32_local _ _,by decide +kernel,by decide,
    ⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ac36 : PrepCert.Site 0x20ac36 (Form.jmp8 0x2f) :=
  ⟨PrepCert.Form.jmp8_ok _,PrepCert.Form.jmp8_local _,by decide +kernel,by decide,
    ⟨2,.pure,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

end Kernel.Proofs.Direct.PrepMemory
