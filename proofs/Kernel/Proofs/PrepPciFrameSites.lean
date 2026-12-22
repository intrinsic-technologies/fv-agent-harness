import Kernel.Proofs.PrepPciCall
import Kernel.Proofs.PrepQuietNear
import Kernel.Proofs.PrepMapLift

namespace Kernel.Proofs.Direct.PrepPci
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip20b100 : PrepCert.Site 0x20b100 (PrepCert.Form.push 0x55) :=
  ⟨PrepCert.Form.push_ok _ (by decide),
    PrepCert.Form.push_local _,by decide +kernel,by decide,
    ⟨1,.push,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b101 : PrepCert.Site 0x20b101 (Form.move 0x48 0xe5) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b104 : PrepCert.Site 0x20b104 (PrepCert.Form.pushX 0x41 0x57) :=
  ⟨PrepCert.Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    PrepCert.Form.pushX_local _ _,by decide +kernel,by decide,
    ⟨2,.push,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b106 : PrepCert.Site 0x20b106 (PrepCert.Form.pushX 0x41 0x56) :=
  ⟨PrepCert.Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    PrepCert.Form.pushX_local _ _,by decide +kernel,by decide,
    ⟨2,.push,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b108 : PrepCert.Site 0x20b108 (PrepCert.Form.pushX 0x41 0x54) :=
  ⟨PrepCert.Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    PrepCert.Form.pushX_local _ _,by decide +kernel,by decide,
    ⟨2,.push,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b10a : PrepCert.Site 0x20b10a (PrepCert.Form.push 0x53) :=
  ⟨PrepCert.Form.push_ok _ (by decide),
    PrepCert.Form.push_local _,by decide +kernel,by decide,
    ⟨1,.push,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b6cd : PrepCert.Site 0x20b6cd (Form.move32 0xd8) :=
  ⟨PrepCert.Form.move32_ok _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b6cf : PrepCert.Site 0x20b6cf (PrepCert.Form.pop 0x5b) :=
  ⟨PrepCert.Form.pop_ok _ (by decide),
    PrepCert.Form.pop_local _,by decide +kernel,by decide,
    ⟨1,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b6d0 : PrepCert.Site 0x20b6d0 (PrepCert.Form.popX 0x41 0x5c) :=
  ⟨PrepCert.Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    PrepCert.Form.popX_local _ _,by decide +kernel,by decide,
    ⟨2,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b6d2 : PrepCert.Site 0x20b6d2 (PrepCert.Form.popX 0x41 0x5e) :=
  ⟨PrepCert.Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    PrepCert.Form.popX_local _ _,by decide +kernel,by decide,
    ⟨2,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b6d4 : PrepCert.Site 0x20b6d4 (PrepCert.Form.popX 0x41 0x5f) :=
  ⟨PrepCert.Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    PrepCert.Form.popX_local _ _,by decide +kernel,by decide,
    ⟨2,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b6d6 : PrepCert.Site 0x20b6d6 (PrepCert.Form.pop 0x5d) :=
  ⟨PrepCert.Form.pop_ok _ (by decide),
    PrepCert.Form.pop_local _,by decide +kernel,by decide,
    ⟨1,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b6d7 : PrepCert.Site 0x20b6d7 (PrepCert.Form.ret) :=
  ⟨PrepCert.Form.ret_ok,
    PrepCert.Form.ret_local,by decide +kernel,by decide,
    ⟨1,.load,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae40 : PrepCert.Site 0x20ae40 (Form.move32 0xc1) :=
  ⟨PrepCert.Form.move32_ok _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae42 : PrepCert.Site 0x20ae42 (PrepCert.Form.load64 0x48 0 (.base 5 (.d8 0xb0))) :=
  ⟨PrepCert.Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load64_local _ _ _,by decide +kernel,by decide,
    ⟨4,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae46 : PrepCert.Site 0x20ae46 (PrepMap.test32 0xc9) :=
  ⟨PrepMap.test32_prep _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae48 : PrepCert.Site 0x20ae48 (PrepCert.Form.jccNear 5 0xfffffc8a) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.jccNear_local _ _,by decide +kernel,by decide,
    ⟨6,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

end Kernel.Proofs.Direct.PrepPci
