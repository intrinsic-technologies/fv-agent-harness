import Kernel.Proofs.PrepMapLift
import Kernel.Proofs.PrepCertExtra
import Kernel.Proofs.PrepPciForms
import Kernel.Proofs.PrepQuietNear

namespace Kernel.Proofs.Direct.PrepPci
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem ip20b3a8 : PrepCert.Site 0x20b3a8 (Form.xor32 0xdb) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b3b6 : PrepCert.Site 0x20b3b6 (cmpAx 0xff) :=
  ⟨cmpAx_prep _,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨4,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b3ba : PrepCert.Site 0x20b3ba (PrepCert.Form.jccNear 5 0x30d) :=
  ⟨PrepCert.Form.jccNear_ok _ _,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨6,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b3ca : PrepCert.Site 0x20b3ca (PrepCert.Form.move32X 0x41 0xce) :=
  ⟨PrepCert.Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b3cd : PrepCert.Site 0x20b3cd (Form.cmp32 0xf9 31) :=
  ⟨PrepCert.Form.cmp32_ok _ _ rfl rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b3d0 : PrepCert.Site 0x20b3d0 (Form.jcc 4 0x16) :=
  ⟨PrepCert.Form.jcc_ok _ _,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b3db : PrepCert.Site 0x20b3db (PrepMap.add32Imm8 0xc3 8) :=
  ⟨PrepMap.add32Imm8_prep _ _ rfl rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b3de : PrepCert.Site 0x20b3de (PrepMap.lea32X 0x41 1 (.base 14 (.d8 1))) :=
  ⟨PrepMap.lea32X_prep _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b3e2 : PrepCert.Site 0x20b3e2 (cmpAx 0xff) :=
  ⟨cmpAx_prep _,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨4,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b3e6 : PrepCert.Site 0x20b3e6 (Form.jcc 4 0xe2) :=
  ⟨PrepCert.Form.jcc_ok _ _,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b3e8 : PrepCert.Site 0x20b3e8 (Form.xor32 0xdb) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b3ea : PrepCert.Site 0x20b3ea (PrepCert.Form.cmp32X 0x41 0xfe 31) :=
  ⟨PrepCert.Form.cmp32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨4,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b3ee : PrepCert.Site 0x20b3ee (PrepCert.Form.jccNear 2 0x2d9) :=
  ⟨PrepCert.Form.jccNear_ok _ _,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨6,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

end Kernel.Proofs.Direct.PrepPci
