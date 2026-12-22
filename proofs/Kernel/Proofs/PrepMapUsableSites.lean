import Kernel.Proofs.PrepCert
import Kernel.Proofs.PrepMapLift
import Kernel.Proofs.PrepQuietNear

namespace Kernel.Proofs.Direct.PrepMap
open X86Proofs
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3100000

theorem ip20a835 : PrepCert.Site 0x20a835 (Form.test64 0x4d 0xf6) :=
  ⟨PrepCert.Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a838 : PrepCert.Site 0x20a838 (PrepCert.Form.load64 0x48 7 (.base 5 (.d8 0xc0))) :=
  ⟨PrepCert.Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load64_local _ _ _,by decide +kernel,by decide,
    ⟨4,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a83c : PrepCert.Site 0x20a83c (Form.cmov64 0x48 4 0xf9) :=
  ⟨PrepCert.Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a840 : PrepCert.Site 0x20a840 (PrepCert.Form.store64 0x48 7 (.base 5 (.d8 0xc0))) :=
  ⟨PrepCert.Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.store64_local _ _ _,by decide +kernel,by decide,
    ⟨4,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a844 : PrepCert.Site 0x20a844 (Form.cmpImm32 0x49 0xfa 0x40000000) :=
  ⟨PrepCert.Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨7,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a84b : PrepCert.Site 0x20a84b (PrepCert.Form.load32 1 (.base 5 (.d8 0xd0))) :=
  ⟨PrepCert.Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32_local _ _,by decide +kernel,by decide,
    ⟨3,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a84e : PrepCert.Site 0x20a84e (Form.move32 0xcb) :=
  ⟨PrepCert.Form.move32_ok _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a850 : PrepCert.Site 0x20a850 (cmov32X 0x41 3 0xdc) :=
  ⟨cmov32X_prep _ _ _ (by unfold RexNoWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a854 : PrepCert.Site 0x20a854 (Form.cmpImm32 0x49 0xfe 0x100001) :=
  ⟨PrepCert.Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨7,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a85b : PrepCert.Site 0x20a85b (cmov32 3 0xd9) :=
  ⟨cmov32_prep _ _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a85e : PrepCert.Site 0x20a85e (Form.imm64 0x48 0xb9 0x3fffffffff) :=
  ⟨PrepCert.Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨10,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a868 : PrepCert.Site 0x20a868 (Form.cmp64 0x49 0xca) :=
  ⟨PrepCert.Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a86b : PrepCert.Site 0x20a86b (PrepCert.Form.load32 7 (.base 5 (.d8 0xc8))) :=
  ⟨PrepCert.Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32_local _ _,by decide +kernel,by decide,
    ⟨3,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a86e : PrepCert.Site 0x20a86e (Form.move32 0xf9) :=
  ⟨PrepCert.Form.move32_ok _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a870 : PrepCert.Site 0x20a870 (cmov32X 0x41 7 0xcc) :=
  ⟨cmov32X_prep _ _ _ (by unfold RexNoWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a874 : PrepCert.Site 0x20a874 (Form.move 0x4d 0xc3) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a877 : PrepCert.Site 0x20a877 (Form.cmp64 0x4d 0xc6) :=
  ⟨PrepCert.Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a87a : PrepCert.Site 0x20a87a (cmov32 3 0xcf) :=
  ⟨cmov32_prep _ _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a87d : PrepCert.Site 0x20a87d (Form.lea 0x49 7 (.base 8 (.d32 0xa81ffffe))) :=
  ⟨PrepCert.Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨7,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a884 : PrepCert.Site 0x20a884 (Form.cmp64 0x49 0xfe) :=
  ⟨PrepCert.Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a887 : PrepCert.Site 0x20a887 (Form.jcc 7 0xc) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 7 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a889 : PrepCert.Site 0x20a889 (Form.lea 0x49 7 (.base 11 (.d32 0xa8000000))) :=
  ⟨PrepCert.Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨7,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a890 : PrepCert.Site 0x20a890 (Form.cmp64 0x49 0xfa) :=
  ⟨PrepCert.Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a893 : PrepCert.Site 0x20a893 (Form.jcc 3 0x18) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 3 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a895 : PrepCert.Site 0x20a895 (Form.lea 0x49 7 (.base 11 (.d32 0xea600ffe))) :=
  ⟨PrepCert.Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨7,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a89c : PrepCert.Site 0x20a89c (Form.cmp64 0x49 0xfe) :=
  ⟨PrepCert.Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a89f : PrepCert.Site 0x20a89f (Form.jcc 7 0x75) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 7 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a8a1 : PrepCert.Site 0x20a8a1 (Form.lea 0x49 7 (.base 11 (.d32 0xea600000))) :=
  ⟨PrepCert.Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨7,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a8a8 : PrepCert.Site 0x20a8a8 (Form.cmp64 0x49 0xfa) :=
  ⟨PrepCert.Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a8ab : PrepCert.Site 0x20a8ab (Form.jcc 2 0x69) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

end Kernel.Proofs.Direct.PrepMap
