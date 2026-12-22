import Kernel.Proofs.PrepCertExtra
import Kernel.Proofs.PrepMapLift
import Kernel.Proofs.PrepPciForms
import Kernel.Proofs.PrepQuietNear

namespace Kernel.Proofs.Direct.PrepPci
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip20b40d : PrepCert.Site 0x20b40d (PrepMap.test32 0xc0) :=
  ⟨PrepMap.test32_prep _ rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b40f : PrepCert.Site 0x20b40f (PrepCert.Form.jccNear 5 0x2b8) :=
  ⟨PrepCert.Form.jccNear_ok _ _,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨6,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b44c : PrepCert.Site 0x20b44c (Form.xor32 0xdb) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b44e : PrepCert.Site 0x20b44e (Form.compare8 0x49 0xfe 5) :=
  ⟨PrepCert.Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b452 : PrepCert.Site 0x20b452 (PrepCert.Form.jccNear 2 0x275) :=
  ⟨PrepCert.Form.jccNear_ok _ _,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨6,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b49c : PrepCert.Site 0x20b49c (cmpEax 0xffffe000) :=
  ⟨cmpEax_prep _,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨5,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b4a1 : PrepCert.Site 0x20b4a1 (Form.jcc 5 0x41) :=
  ⟨PrepCert.Form.jcc_ok _ _,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b4e7 : PrepCert.Site 0x20b4e7 (PrepCert.Form.xor32X 0x45 0xf6) :=
  ⟨PrepCert.Form.xor32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨3,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b531 : PrepCert.Site 0x20b531 (Form.xor32 0xdb) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b538 : PrepCert.Site 0x20b538 (PrepMap.test32 0xc0) :=
  ⟨PrepMap.test32_prep _ rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b53a : PrepCert.Site 0x20b53a (Form.jcc 5 0x42) :=
  ⟨PrepCert.Form.jcc_ok _ _,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b58b : PrepCert.Site 0x20b58b (PrepCert.Form.xor32X 0x45 0xf6) :=
  ⟨PrepCert.Form.xor32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨3,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b5d5 : PrepCert.Site 0x20b5d5 (cmpEax 0xa8000000) :=
  ⟨cmpEax_prep _,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨5,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b5da : PrepCert.Site 0x20b5da (PrepCert.Form.jccNear 5 0xb9) :=
  ⟨PrepCert.Form.jccNear_ok _ _,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨6,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b617 : PrepCert.Site 0x20b617 (Form.compare8 0x49 0xfe 5) :=
  ⟨PrepCert.Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b61b : PrepCert.Site 0x20b61b (Form.jcc 2 0x7c) :=
  ⟨PrepCert.Form.jcc_ok _ _,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

end Kernel.Proofs.Direct.PrepPci
