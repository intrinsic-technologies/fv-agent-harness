import Kernel.Proofs.PrepCopyPoints
import Kernel.Proofs.PrepCertMemory
import Kernel.Proofs.PrepCopyCaller
import Kernel.Proofs.PrepCopyMove

namespace Kernel.Proofs.Direct.PrepCopy
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem ip206e60 : PrepCert.Site 0x206e60 (PrepCert.Form.push 0x55) :=
  ⟨PrepCert.Form.push_ok _ (by decide), PrepCert.Form.push_local _,
    Bus.ip206e60.bytes, by decide, ⟨1,.push,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206e61 : PrepCert.Site 0x206e61 (Form.move 0x48 0xe5) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206e61.bytes, by decide, ⟨3,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206e64 : PrepCert.Site 0x206e64 (Form.move 0x48 0xf8) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206e64.bytes, by decide, ⟨3,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206e67 : PrepCert.Site 0x206e67 (Form.test64 0x48 0xd2) :=
  ⟨PrepCert.Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206e67.bytes, by decide, ⟨3,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206e6a : PrepCert.Site 0x206e6a (Form.jcc 4 0x14) :=
  ⟨PrepCert.Form.jcc_ok _ _, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206e6a.bytes, by decide, ⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip206e6c : PrepCert.Site 0x206e6c (Form.xor32 0xc9) :=
  ⟨PrepCert.Form.xor32_ok _ rfl, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206e6c.bytes, by decide, ⟨2,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206e6e : PrepCert.Site 0x206e6e (Form.nop2) :=
  ⟨PrepCert.Form.nop2_ok, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206e6e.bytes, by decide, ⟨2,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206e70 : PrepCert.Site 0x206e70 (PrepCert.Form.read8 7 (.sib 6 (some 1) 0 .none)) :=
  ⟨PrepCert.Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, PrepCert.Form.read8_local _ _,
    Bus.ip206e70.bytes, by decide, ⟨4,.load,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206e74 : PrepCert.Site 0x206e74 (PrepCert.Form.store8X 0x40 7 (.sib 0 (some 1) 0 .none)) :=
  ⟨PrepCert.Form.store8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, PrepCert.Form.store8X_local _ _ _,
    Bus.ip206e74.bytes, by decide, ⟨4,.store,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem high206e74 : PrepCert.Site 0x206e74 (PrepCert.Form.storeHigh8X 0x40 7 (.sib 0 (some 1) 0 .none)) :=
  ⟨PrepCert.Form.storeHigh8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, PrepCert.Form.storeHigh8X_local _ _ _,
    Bus.ip206e74.bytes, by decide, ⟨4,.store,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206e78 : PrepCert.Site 0x206e78 (Form.inc64 0x48 0xc1) :=
  ⟨PrepCert.Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206e78.bytes, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206e7b : PrepCert.Site 0x206e7b (Form.cmp64 0x48 0xca) :=
  ⟨PrepCert.Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206e7b.bytes, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206e7e : PrepCert.Site 0x206e7e (Form.jcc 5 0xf0) :=
  ⟨PrepCert.Form.jcc_ok _ _, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206e7e.bytes, by decide, ⟨2,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip206e80 : PrepCert.Site 0x206e80 (PrepCert.Form.pop 0x5d) :=
  ⟨PrepCert.Form.pop_ok _ (by decide), PrepCert.Form.pop_local _,
    Bus.ip206e80.bytes, by decide, ⟨1,.load,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206e81 : PrepCert.Site 0x206e81 (PrepCert.Form.ret) :=
  ⟨PrepCert.Form.ret_ok, PrepCert.Form.ret_local,
    Bus.ip206e81.bytes, by decide, ⟨1,.load,fun _ => true,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206e90 : PrepCert.Site 0x206e90 (PrepCert.Form.push 0x55) :=
  ⟨PrepCert.Form.push_ok _ (by decide), PrepCert.Form.push_local _,
    Bus.ip206e90.bytes, by decide, ⟨1,.push,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206e91 : PrepCert.Site 0x206e91 (Form.move 0x48 0xe5) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206e91.bytes, by decide, ⟨3,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206e94 : PrepCert.Site 0x206e94 (Form.move 0x48 0xf8) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206e94.bytes, by decide, ⟨3,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206e97 : PrepCert.Site 0x206e97 (Form.cmp64 0x48 0xf7) :=
  ⟨PrepCert.Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206e97.bytes, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206e9a : PrepCert.Site 0x206e9a (Form.jcc 3 0x26) :=
  ⟨PrepCert.Form.jcc_ok _ _, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206e9a.bytes, by decide, ⟨2,.pure,fun f => condHolds 3 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip206e9c : PrepCert.Site 0x206e9c (Form.test64 0x48 0xd2) :=
  ⟨PrepCert.Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206e9c.bytes, by decide, ⟨3,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206e9f : PrepCert.Site 0x206e9f (Form.jcc 4 0x41) :=
  ⟨PrepCert.Form.jcc_ok _ _, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206e9f.bytes, by decide, ⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip206ea1 : PrepCert.Site 0x206ea1 (Form.xor32 0xc9) :=
  ⟨PrepCert.Form.xor32_ok _ rfl, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206ea1.bytes, by decide, ⟨2,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206ea3 : PrepCert.Site 0x206ea3 (Form.nop [0x66,0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨PrepCert.Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206ea3.bytes, by decide, ⟨13,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206eb0 : PrepCert.Site 0x206eb0 (PrepCert.Form.read8 7 (.sib 6 (some 1) 0 .none)) :=
  ⟨PrepCert.Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, PrepCert.Form.read8_local _ _,
    Bus.ip206eb0.bytes, by decide, ⟨4,.load,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206eb4 : PrepCert.Site 0x206eb4 (PrepCert.Form.store8X 0x40 7 (.sib 0 (some 1) 0 .none)) :=
  ⟨PrepCert.Form.store8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, PrepCert.Form.store8X_local _ _ _,
    Bus.ip206eb4.bytes, by decide, ⟨4,.store,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206eb8 : PrepCert.Site 0x206eb8 (Form.inc64 0x48 0xc1) :=
  ⟨PrepCert.Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206eb8.bytes, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206ebb : PrepCert.Site 0x206ebb (Form.cmp64 0x48 0xca) :=
  ⟨PrepCert.Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206ebb.bytes, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206ebe : PrepCert.Site 0x206ebe (Form.jcc 5 0xf0) :=
  ⟨PrepCert.Form.jcc_ok _ _, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206ebe.bytes, by decide, ⟨2,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip206ec0 : PrepCert.Site 0x206ec0 (Form.jmp8 0x20) :=
  ⟨PrepCert.Form.jmp8_ok _, PrepCert.Form.jmp8_local _,
    Bus.ip206ec0.bytes, by decide, ⟨2,.pure,fun _ => true,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206ec2 : PrepCert.Site 0x206ec2 (Form.test64 0x48 0xd2) :=
  ⟨PrepCert.Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206ec2.bytes, by decide, ⟨3,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206ec5 : PrepCert.Site 0x206ec5 (Form.jcc 4 0x1b) :=
  ⟨PrepCert.Form.jcc_ok _ _, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206ec5.bytes, by decide, ⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip206ec7 : PrepCert.Site 0x206ec7 (Form.move 0x48 0xd1) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206ec7.bytes, by decide, ⟨3,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206eca : PrepCert.Site 0x206eca (Form.nop [0x66] (.sib 0 (some 0) 0 (.d8 0))) :=
  ⟨PrepCert.Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206eca.bytes, by decide, ⟨6,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206ed0 : PrepCert.Site 0x206ed0 (PrepCert.Form.read8 7 (.sib 6 (some 2) 0 (.d8 0xff))) :=
  ⟨PrepCert.Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, PrepCert.Form.read8_local _ _,
    Bus.ip206ed0.bytes, by decide, ⟨5,.load,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206ed5 : PrepCert.Site 0x206ed5 (PrepCert.Form.store8X 0x40 7 (.sib 0 (some 2) 0 (.d8 0xff))) :=
  ⟨PrepCert.Form.store8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, PrepCert.Form.store8X_local _ _ _,
    Bus.ip206ed5.bytes, by decide, ⟨5,.store,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206eda : PrepCert.Site 0x206eda (Form.dec64 0x48 0xc9) :=
  ⟨PrepCert.Form.dec64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, PrepCert.Form.dec64_local _ _,
    Bus.ip206eda.bytes, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206edd : PrepCert.Site 0x206edd (Form.move 0x48 0xca) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206edd.bytes, by decide, ⟨3,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206ee0 : PrepCert.Site 0x206ee0 (Form.jcc 5 0xee) :=
  ⟨PrepCert.Form.jcc_ok _ _, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Bus.ip206ee0.bytes, by decide, ⟨2,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip206ee2 : PrepCert.Site 0x206ee2 (PrepCert.Form.pop 0x5d) :=
  ⟨PrepCert.Form.pop_ok _ (by decide), PrepCert.Form.pop_local _,
    Bus.ip206ee2.bytes, by decide, ⟨1,.load,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206ee3 : PrepCert.Site 0x206ee3 (PrepCert.Form.ret) :=
  ⟨PrepCert.Form.ret_ok, PrepCert.Form.ret_local,
    Bus.ip206ee3.bytes, by decide, ⟨1,.load,fun _ => true,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20ac01 : PrepCert.Site 0x20ac01 (PrepCert.Form.call 0xffffc25a) :=
  ⟨PrepCert.Form.call_ok _, PrepCert.Form.call_local _,
    point20ac01.bytes, by decide, ⟨5,.push,fun _ => true,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20ac75 : PrepCert.Site 0x20ac75 (PrepCert.Form.call 0xffffc216) :=
  ⟨PrepCert.Form.call_ok _, PrepCert.Form.call_local _,
    point20ac75.bytes, by decide, ⟨5,.push,fun _ => true,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20ac89 : PrepCert.Site 0x20ac89 (PrepCert.Form.call 0xffffc202) :=
  ⟨PrepCert.Form.call_ok _, PrepCert.Form.call_local _,
    point20ac89.bytes, by decide, ⟨5,.push,fun _ => true,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20ac9e : PrepCert.Site 0x20ac9e (PrepCert.Form.call 0xffffc1ed) :=
  ⟨PrepCert.Form.call_ok _, PrepCert.Form.call_local _,
    point20ac9e.bytes, by decide, ⟨5,.push,fun _ => true,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20ad23 : PrepCert.Site 0x20ad23 (PrepCert.Form.call 0xffffc138) :=
  ⟨PrepCert.Form.call_ok _, PrepCert.Form.call_local _,
    point20ad23.bytes, by decide, ⟨5,.push,fun _ => true,rfl⟩, by prep_upper, by prep_df⟩

end Kernel.Proofs.Direct.PrepCopy
