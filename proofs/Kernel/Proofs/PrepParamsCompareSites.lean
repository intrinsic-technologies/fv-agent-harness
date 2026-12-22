import Kernel.Proofs.PrepParamsByteLift
import Kernel.Proofs.PrepCertMemory
import Kernel.Proofs.PrepMapLift

namespace Kernel.Proofs.Direct.PrepParams
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem ip206f10 : PrepCert.Site 0x206f10 (PrepCert.Form.push 0x55) :=
  ⟨PrepCert.Form.push_ok _ (by decide),
   PrepCert.Form.push_local _,
   by decide +kernel, by decide, ⟨1,.push,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206f11 : PrepCert.Site 0x206f11 (Direct.Form.move 0x48 0xe5) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206f14 : PrepCert.Site 0x206f14 (Direct.Form.test64 0x48 0xd2) :=
  ⟨PrepCert.Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206f17 : PrepCert.Site 0x206f17 (Direct.Form.jcc 4 0x1d) :=
  ⟨PrepCert.Form.jcc_ok _ _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip206f19 : PrepCert.Site 0x206f19 (Direct.Form.xor32 0xc9) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206f1b : PrepCert.Site 0x206f1b (Direct.Form.nop [] (.sib 0 (some 0) 0 (.d8 0))) :=
  ⟨PrepCert.Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨5,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206f20 : PrepCert.Site 0x206f20 (PrepCert.Form.read8 0 (.sib 7 (some 1) 0 .none)) :=
  ⟨PrepCert.Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
   PrepCert.Form.read8_local _ _,
   by decide +kernel, by decide, ⟨4,.load,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206f24 : PrepCert.Site 0x206f24 (PrepCert.Form.read8X 0x44 0 (.sib 6 (some 1) 0 .none)) :=
  ⟨PrepCert.Form.read8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   PrepCert.Form.read8X_local _ _ _,
   by decide +kernel, by decide, ⟨5,.load,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206f29 : PrepCert.Site 0x206f29 (PrepCert.Form.cmpBytesX 0x44 0xc0) :=
  ⟨RegStep.prep (PrepCert.Form.cmpBytesX_raw _ _ (by unfold RexPrefix; decide) rfl),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206f2c : PrepCert.Site 0x206f2c (Direct.Form.jcc 5 0xc) :=
  ⟨PrepCert.Form.jcc_ok _ _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip206f2e : PrepCert.Site 0x206f2e (Direct.Form.inc64 0x48 0xc1) :=
  ⟨PrepCert.Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206f31 : PrepCert.Site 0x206f31 (Direct.Form.cmp64 0x48 0xca) :=
  ⟨PrepCert.Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206f34 : PrepCert.Site 0x206f34 (Direct.Form.jcc 5 0xea) :=
  ⟨PrepCert.Form.jcc_ok _ _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip206f36 : PrepCert.Site 0x206f36 (Direct.Form.xor32 0xc0) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206f38 : PrepCert.Site 0x206f38 (PrepCert.Form.pop 0x5d) :=
  ⟨PrepCert.Form.pop_ok _ (by decide),
   PrepCert.Form.pop_local _,
   by decide +kernel, by decide, ⟨1,.load,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206f39 : PrepCert.Site 0x206f39 (PrepCert.Form.ret) :=
  ⟨PrepCert.Form.ret_ok,
   PrepCert.Form.ret_local,
   by decide +kernel, by decide, ⟨1,.load,fun _ => true,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206f3a : PrepCert.Site 0x206f3a (PrepMap.sub32X 0x44 0xc0) :=
  ⟨PrepMap.sub32X_prep _ _ (by unfold RexNoWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206f3d : PrepCert.Site 0x206f3d (PrepCert.Form.pop 0x5d) :=
  ⟨PrepCert.Form.pop_ok _ (by decide),
   PrepCert.Form.pop_local _,
   by decide +kernel, by decide, ⟨1,.load,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206f3e : PrepCert.Site 0x206f3e (PrepCert.Form.ret) :=
  ⟨PrepCert.Form.ret_ok,
   PrepCert.Form.ret_local,
   by decide +kernel, by decide, ⟨1,.load,fun _ => true,rfl⟩, by prep_upper, by prep_df⟩

end Kernel.Proofs.Direct.PrepParams
