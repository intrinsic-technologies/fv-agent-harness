import Kernel.Proofs.PrepCert
import Kernel.Proofs.PrepMapLift
import Kernel.Proofs.PrepQuietNear
import Kernel.Proofs.PrepMapBytes
import Kernel.Proofs.PrepParamsByteLift

namespace Kernel.Proofs.Direct.PrepMap
open X86Proofs
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3100000

theorem ip20a7b0 : PrepCert.Site 0x20a7b0 (PrepCert.Form.move32X 0x41 0xf3) :=
  ⟨PrepCert.Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a7b3 : PrepCert.Site 0x20a7b3 (PrepCert.Form.load32X 0x41 7 (.base 11 .none)) :=
  ⟨PrepCert.Form.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32X_local _ _ _,by decide +kernel,by decide,
    ⟨3,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a7b6 : PrepCert.Site 0x20a7b6 (Form.imm32X 0x41 0xbc 1) :=
  ⟨PrepCert.Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a7bc : PrepCert.Site 0x20a7bc (Form.cmp32 0xff 0x14) :=
  ⟨PrepCert.Form.cmp32_ok _ _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a7bf : PrepCert.Site 0x20a7bf (Form.jcc 2 0x2f) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a7c1 : PrepCert.Site 0x20a7c1 (add32Imm8 0xc1 0xfc) :=
  ⟨add32Imm8_prep _ _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a7c4 : PrepCert.Site 0x20a7c4 (cmpReg32 0xcf) :=
  ⟨cmpReg32_prep _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a7c6 : PrepCert.Site 0x20a7c6 (Form.jcc 7 0x28) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 7 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a7c8 : PrepCert.Site 0x20a7c8 (PrepCert.Form.load64 0x4d 6 (.base 11 (.d8 4))) :=
  ⟨PrepCert.Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load64_local _ _ _,by decide +kernel,by decide,
    ⟨4,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a7cc : PrepCert.Site 0x20a7cc (PrepCert.Form.load64 0x49 1 (.base 11 (.d8 0xc))) :=
  ⟨PrepCert.Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load64_local _ _ _,by decide +kernel,by decide,
    ⟨4,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a7d0 : PrepCert.Site 0x20a7d0 (Form.move 0x4d 0xf2) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a7d3 : PrepCert.Site 0x20a7d3 (Form.add64 0x49 0xca) :=
  ⟨PrepCert.Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a7d6 : PrepCert.Site 0x20a7d6 (Form.jcc 2 0x18) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a7d8 : PrepCert.Site 0x20a7d8 (add32 0xfe) :=
  ⟨add32_prep _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a7da : PrepCert.Site 0x20a7da (add32Imm8 0xc6 4) :=
  ⟨add32Imm8_prep _ _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a7dd : PrepCert.Site 0x20a7dd (Form.test64 0x48 0xc9) :=
  ⟨PrepCert.Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a7e0 : PrepCert.Site 0x20a7e0 (Form.jcc 4 0x3d) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a7e2 : PrepCert.Site 0x20a7e2 (Form.cmp64 0x49 0xde) :=
  ⟨PrepCert.Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a7e5 : PrepCert.Site 0x20a7e5 (Form.jcc 3 0x43) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 3 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a7f3 : PrepCert.Site 0x20a7f3 (PrepCert.Form.cmp32X 0x41 0xfc 3) :=
  ⟨PrepCert.Form.cmp32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨4,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a7f7 : PrepCert.Site 0x20a7f7 (Form.jcc 4 9) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a7f9 : PrepCert.Site 0x20a7f9 (test32X 0x45 0xe4) :=
  ⟨test32X_prep _ _ (by unfold RexNoWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a7fc : PrepCert.Site 0x20a7fc (PrepCert.Form.jccNear 5 0xfffffe16) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a802 : PrepCert.Site 0x20a802 (Form.move32 0xd1) :=
  ⟨PrepCert.Form.move32_ok _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a804 : PrepCert.Site 0x20a804 (sub32 0xf1) :=
  ⟨sub32_prep _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a806 : PrepCert.Site 0x20a806 (PrepCert.Form.setByteX 0x41 7 0xc1) :=
  ⟨PrepParams.RegStep.prep (PrepCert.Form.setByteX_raw _ _ _ (by unfold RexPrefix; decide) rfl),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a80a : PrepCert.Site 0x20a80a (Form.cmp32 0xf9 0x18) :=
  ⟨PrepCert.Form.cmp32_ok _ _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a80d : PrepCert.Site 0x20a80d (PrepCert.Form.jccNear 2 0xfffffe05) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a813 : PrepCert.Site 0x20a813 (Form.move 0x4c 0xd3) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a816 : PrepCert.Site 0x20a816 (cmpReg32 0xf2) :=
  ⟨cmpReg32_prep _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a818 : PrepCert.Site 0x20a818 (Form.jcc 7 0x96) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 7 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a82f : PrepCert.Site 0x20a82f (PrepCert.Form.jccNear 5 0x86) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

end Kernel.Proofs.Direct.PrepMap
