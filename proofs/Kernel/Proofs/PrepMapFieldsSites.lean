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

theorem ip20a536 : PrepCert.Site 0x20a536 (not32 0xd1) :=
  ⟨not32_prep _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a538 : PrepCert.Site 0x20a538 (PrepCert.Form.testByte 0xc1 0x4c) :=
  ⟨PrepParams.RegStep.prep (PrepCert.Form.testByte_raw _ _ rfl rfl (by decide)),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a53b : PrepCert.Site 0x20a53b (PrepCert.Form.jccNear 5 0x597) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a541 : PrepCert.Site 0x20a541 (PrepCert.Form.load32X 0x41 2 (.base 15 (.d8 0x2c))) :=
  ⟨PrepCert.Form.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32X_local _ _ _,by decide +kernel,by decide,
    ⟨4,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a545 : PrepCert.Site 0x20a545 (cmpImm32 0xfa 0x1000) :=
  ⟨cmpImm32_prep _ _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a54b : PrepCert.Site 0x20a54b (PrepCert.Form.jccNear 7 0x587) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun f => condHolds 7 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a551 : PrepCert.Site 0x20a551 (Form.xor32 0xc9) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a553 : PrepCert.Site 0x20a553 (test32 0xd2) :=
  ⟨test32_prep _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a555 : PrepCert.Site 0x20a555 (Form.jcc 4 0x64) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a557 : PrepCert.Site 0x20a557 (PrepCert.Form.load32X 0x41 6 (.base 15 (.d8 0x30))) :=
  ⟨PrepCert.Form.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32X_local _ _ _,by decide +kernel,by decide,
    ⟨4,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a55b : PrepCert.Site 0x20a55b (lea32 7 (.base 6 (.d32 0xc0000000))) :=
  ⟨lea32_prep _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a561 : PrepCert.Site 0x20a561 (cmpImm32 0xff 0xc0001000) :=
  ⟨cmpImm32_prep _ _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a567 : PrepCert.Site 0x20a567 (Form.jcc 2 0x52) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a569 : PrepCert.Site 0x20a569 (Form.imm32 0xbf 0x40000000) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a56e : PrepCert.Site 0x20a56e (sub32 0xf7) :=
  ⟨sub32_prep _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a570 : PrepCert.Site 0x20a570 (cmpReg32 0xd7) :=
  ⟨cmpReg32_prep _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a572 : PrepCert.Site 0x20a572 (Form.jcc 2 0x47) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a574 : PrepCert.Site 0x20a574 (add32 0xf2) :=
  ⟨add32_prep _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a576 : PrepCert.Site 0x20a576 (PrepCert.Form.store32 6 (.base 5 (.d32 0xffffff48))) :=
  ⟨PrepCert.Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.store32_local _ _,by decide +kernel,by decide,
    ⟨6,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a57c : PrepCert.Site 0x20a57c (PrepCert.Form.store32 2 (.base 5 (.d32 0xffffff4c))) :=
  ⟨PrepCert.Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.store32_local _ _,by decide +kernel,by decide,
    ⟨6,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a582 : PrepCert.Site 0x20a582 (Form.imm32 0xb9 1) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a587 : PrepCert.Site 0x20a587 (cmpImm32 0xfa 0x9e001) :=
  ⟨cmpImm32_prep _ _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a58d : PrepCert.Site 0x20a58d (Form.jcc 2 0x2c) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a58f : PrepCert.Site 0x20a58f (cmpImm32 0xfe 0x100000) :=
  ⟨cmpImm32_prep _ _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a595 : PrepCert.Site 0x20a595 (Form.jcc 2 8) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a597 : PrepCert.Site 0x20a597 (cmpImm32 0xfa 0x200001) :=
  ⟨cmpImm32_prep _ _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a59d : PrepCert.Site 0x20a59d (Form.jcc 2 0x1c) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a59f : PrepCert.Site 0x20a59f (Form.cmpImm32 0x48 0xfe 0x62b000) :=
  ⟨PrepCert.Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨7,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a5a6 : PrepCert.Site 0x20a5a6 (Form.jcc 2 8) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a5a8 : PrepCert.Site 0x20a5a8 (cmpImm32 0xfa 0x1200001) :=
  ⟨cmpImm32_prep _ _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a5ae : PrepCert.Site 0x20a5ae (Form.jcc 2 0xb) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a5b0 : PrepCert.Site 0x20a5b0 (Form.xor32 0xc9) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a5b2 : PrepCert.Site 0x20a5b2 (cmpImm32 0xfe 0x21a00000) :=
  ⟨cmpImm32_prep _ _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a5b8 : PrepCert.Site 0x20a5b8 (PrepCert.Form.setByte 3 0xc1) :=
  ⟨PrepParams.RegStep.prep (PrepCert.Form.setByte_raw _ _ rfl (by decide)),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a5bb : PrepCert.Site 0x20a5bb (test32 0xc9) :=
  ⟨test32_prep _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a5bd : PrepCert.Site 0x20a5bd (PrepCert.Form.jccNear 4 0x515) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

end Kernel.Proofs.Direct.PrepMap
