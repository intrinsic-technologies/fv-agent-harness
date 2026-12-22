import Kernel.Proofs.ZeroPage
import Kernel.Proofs.PrepCertMemory

namespace Kernel.Proofs.Direct.PrepQuiet.Page
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

theorem ip20ac31 : PrepCert.Site 0x20ac31 (PrepCert.Form.call 0xffffc30a) :=
  ⟨PrepCert.Form.call_ok _,
    PrepCert.Form.call_local _,
    by decide +kernel,by decide,⟨5,.push,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

theorem ip206f40 : PrepCert.Site 0x206f40 (PrepCert.Form.push 0x55) :=
  ⟨PrepCert.Form.push_ok _ (by decide),
    PrepCert.Form.push_local _,
    ZeroPage.ip206f40.bytes,by decide,⟨1,.push,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip206f41 : PrepCert.Site 0x206f41 (Form.move 0x48 0xe5) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    ZeroPage.ip206f41.bytes,by decide,⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip206f44 : PrepCert.Site 0x206f44 (Form.move 0x48 0xf9) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    ZeroPage.ip206f44.bytes,by decide,⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip206f47 : PrepCert.Site 0x206f47 (Form.shr64 0x48 0xe9 0x20) :=
  ⟨PrepCert.Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    ZeroPage.ip206f47.bytes,by decide,⟨4,.bits 2,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip206f4b : PrepCert.Site 0x206f4b (Form.imm64 0x48 0xb8 0xffff800000000000) :=
  ⟨PrepCert.Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    ZeroPage.ip206f4b.bytes,by decide,⟨10,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip206f55 : PrepCert.Site 0x206f55 (Form.add64 0x48 0xf8) :=
  ⟨PrepCert.Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    ZeroPage.ip206f55.bytes,by decide,⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip206f58 : PrepCert.Site 0x206f58 (Form.test64 0x48 0xc9) :=
  ⟨PrepCert.Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    ZeroPage.ip206f58.bytes,by decide,⟨3,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip206f5b : PrepCert.Site 0x206f5b (Form.cmov64 0x48 4 0xc7) :=
  ⟨PrepCert.Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    ZeroPage.ip206f5b.bytes,by decide,⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip206f5f : PrepCert.Site 0x206f5f (Form.xor32 0xc9) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    ZeroPage.ip206f5f.bytes,by decide,⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip206f61 : PrepCert.Site 0x206f61 (Form.nop [0x66,0x66,0x66,0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨PrepCert.Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    ZeroPage.ip206f61.bytes,by decide,⟨15,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip206f70 : PrepCert.Site 0x206f70 (PrepCert.Form.storeImm 0x48 (.sib 0 (some 1) 3 .none) 0) :=
  ⟨PrepCert.Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.storeImm_local _ _ _,
    ZeroPage.ip206f70.bytes,by decide,⟨8,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip206f78 : PrepCert.Site 0x206f78 (Form.inc64 0x48 0xc1) :=
  ⟨PrepCert.Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    ZeroPage.ip206f78.bytes,by decide,⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip206f7b : PrepCert.Site 0x206f7b (Form.cmpImm32 0x48 0xf9 0x200) :=
  ⟨PrepCert.Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    ZeroPage.ip206f7b.bytes,by decide,⟨7,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip206f82 : PrepCert.Site 0x206f82 (Form.jcc 5 0xec) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    ZeroPage.ip206f82.bytes,by decide,⟨2,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip206f84 : PrepCert.Site 0x206f84 (PrepCert.Form.pop 0x5d) :=
  ⟨PrepCert.Form.pop_ok _ (by decide),
    PrepCert.Form.pop_local _,
    ZeroPage.ip206f84.bytes,by decide,⟨1,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip206f85 : PrepCert.Site 0x206f85 (PrepCert.Form.ret) :=
  ⟨PrepCert.Form.ret_ok,
    PrepCert.Form.ret_local,
    ZeroPage.ip206f85.bytes,by decide,⟨1,.load,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

end Kernel.Proofs.Direct.PrepQuiet.Page
