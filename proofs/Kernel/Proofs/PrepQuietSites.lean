import Kernel.Proofs.PrepQuietNear
import Kernel.Proofs.PrepQuietPins
import Kernel.Proofs.PrepCertRegisters
import Kernel.Proofs.PrepCertMemory

namespace Kernel.Proofs.Direct.PrepQuiet
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem ip206ef0 : PrepCert.Site 0x206ef0 (PrepCert.Form.push 0x55) :=
  ⟨PrepCert.Form.push_ok _ (by decide),
    PrepCert.Form.push_local _,
    Fill.ip206ef0.bytes,by decide,⟨1,.push,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip206ef1 : PrepCert.Site 0x206ef1 (Form.move 0x48 0xe5) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Fill.ip206ef1.bytes,by decide,⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip206ef4 : PrepCert.Site 0x206ef4 (Form.move 0x48 0xf8) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Fill.ip206ef4.bytes,by decide,⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip206ef7 : PrepCert.Site 0x206ef7 (Form.test64 0x48 0xd2) :=
  ⟨PrepCert.Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Fill.ip206ef7.bytes,by decide,⟨3,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip206efa : PrepCert.Site 0x206efa (Form.jcc 4 0x10) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Fill.ip206efa.bytes,by decide,⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip206efc : PrepCert.Site 0x206efc (Form.xor32 0xc9) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Fill.ip206efc.bytes,by decide,⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip206efe : PrepCert.Site 0x206efe (Form.nop2) :=
  ⟨PrepCert.Form.nop2_ok,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Fill.ip206efe.bytes,by decide,⟨2,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip206f00 : PrepCert.Site 0x206f00 (PrepCert.Form.store8X 0x40 6 (.sib 0 (some 1) 0 .none)) :=
  ⟨PrepCert.Form.store8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.store8X_local _ _ _,
    Fill.ip206f00.bytes,by decide,⟨4,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip206f04 : PrepCert.Site 0x206f04 (Form.inc64 0x48 0xc1) :=
  ⟨PrepCert.Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Fill.ip206f04.bytes,by decide,⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip206f07 : PrepCert.Site 0x206f07 (Form.cmp64 0x48 0xca) :=
  ⟨PrepCert.Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Fill.ip206f07.bytes,by decide,⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip206f0a : PrepCert.Site 0x206f0a (Form.jcc 5 0xf4) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Fill.ip206f0a.bytes,by decide,⟨2,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip206f0c : PrepCert.Site 0x206f0c (PrepCert.Form.pop 0x5d) :=
  ⟨PrepCert.Form.pop_ok _ (by decide),
    PrepCert.Form.pop_local _,
    Fill.ip206f0c.bytes,by decide,⟨1,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip206f0d : PrepCert.Site 0x206f0d (PrepCert.Form.ret) :=
  ⟨PrepCert.Form.ret_ok,
    PrepCert.Form.ret_local,
    Fill.ip206f0d.bytes,by decide,⟨1,.load,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae4e : PrepCert.Site 0x20ae4e (Form.imm32 0xbf 0x800000) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Pins.ip20ae4e,by decide,⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae53 : PrepCert.Site 0x20ae53 (Form.imm32 0xba 0x4000) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Pins.ip20ae53,by decide,⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae58 : PrepCert.Site 0x20ae58 (Form.xor32 0xf6) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Pins.ip20ae58,by decide,⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae5a : PrepCert.Site 0x20ae5a (PrepCert.Form.call 0xffffc091) :=
  ⟨PrepCert.Form.call_ok _,
    PrepCert.Form.call_local _,
    Pins.ip20ae5a,by decide,⟨5,.push,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aad1 : PrepCert.Site 0x20aad1 (Form.signed32 0x48 0xc0 0xffffffff) :=
  ⟨PrepCert.Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Pins.ip20aad1,by decide,⟨7,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aad8 : PrepCert.Site 0x20aad8 (Form.addImm32 0x48 0xc4 0xd8) :=
  ⟨PrepCert.Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Pins.ip20aad8,by decide,⟨7,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aadf : PrepCert.Site 0x20aadf (PrepCert.Form.pop 0x5b) :=
  ⟨PrepCert.Form.pop_ok _ (by decide),
    PrepCert.Form.pop_local _,
    Pins.ip20aadf,by decide,⟨1,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aae0 : PrepCert.Site 0x20aae0 (PrepCert.Form.popX 0x41 0x5c) :=
  ⟨PrepCert.Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    PrepCert.Form.popX_local _ _,
    Pins.ip20aae0,by decide,⟨2,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aae2 : PrepCert.Site 0x20aae2 (PrepCert.Form.popX 0x41 0x5d) :=
  ⟨PrepCert.Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    PrepCert.Form.popX_local _ _,
    Pins.ip20aae2,by decide,⟨2,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aae4 : PrepCert.Site 0x20aae4 (PrepCert.Form.popX 0x41 0x5e) :=
  ⟨PrepCert.Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    PrepCert.Form.popX_local _ _,
    Pins.ip20aae4,by decide,⟨2,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aae6 : PrepCert.Site 0x20aae6 (PrepCert.Form.popX 0x41 0x5f) :=
  ⟨PrepCert.Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    PrepCert.Form.popX_local _ _,
    Pins.ip20aae6,by decide,⟨2,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aae8 : PrepCert.Site 0x20aae8 (PrepCert.Form.pop 0x5d) :=
  ⟨PrepCert.Form.pop_ok _ (by decide),
    PrepCert.Form.pop_local _,
    Pins.ip20aae8,by decide,⟨1,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aae9 : PrepCert.Site 0x20aae9 (PrepCert.Form.ret) :=
  ⟨PrepCert.Form.ret_ok,
    PrepCert.Form.ret_local,
    Pins.ip20aae9,by decide,⟨1,.load,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20034b : PrepCert.Site 0x20034b (Form.compare8 0x48 0xf8 0xff) :=
  ⟨PrepCert.Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Pins.ip20034b,by decide,⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae5f : PrepCert.Site 0x20ae5f (PrepCert.Form.jmpNear 0xfffffc6d) :=
  ⟨PrepCert.Form.jmpNear_ok _,
    PrepCert.Form.jmpNear_local _,
    PrepCert.Form.after_cleanup,by decide,⟨5,.pure,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20034f : PrepCert.Site 0x20034f (PrepCert.Form.jccNear 4 0x714b) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.jccNear_local _ _,
    PrepCert.Form.check_halt,by decide,⟨6,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

end Kernel.Proofs.Direct.PrepQuiet
