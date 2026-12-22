import Kernel.Proofs.PrepParamsByteLift
import Kernel.Proofs.PrepCertMemory

namespace Kernel.Proofs.Direct.PrepParams
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem ip206ff0 : PrepCert.Site 0x206ff0 (PrepCert.Form.push 0x55) :=
  ⟨PrepCert.Form.push_ok _ (by decide),
   PrepCert.Form.push_local _,
   by decide +kernel, by decide, ⟨1,.push,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206ff1 : PrepCert.Site 0x206ff1 (Direct.Form.move 0x48 0xe5) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206ff4 : PrepCert.Site 0x206ff4 (Direct.Form.xor32 0xc0) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206ff6 : PrepCert.Site 0x206ff6 (Direct.Form.test64 0x48 0xf6) :=
  ⟨PrepCert.Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip206ff9 : PrepCert.Site 0x206ff9 (Direct.Form.jcc 4 0x16) :=
  ⟨PrepCert.Form.jcc_ok _ _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip206ffb : PrepCert.Site 0x206ffb (Direct.Form.nop [] (.sib 0 (some 0) 0 (.d8 0))) :=
  ⟨PrepCert.Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨5,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip207000 : PrepCert.Site 0x207000 (PrepCert.Form.cmpMemImm8 (.sib 7 (some 0) 0 .none) 0) :=
  ⟨PrepCert.Form.cmpMemImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
   PrepCert.Form.cmpMemImm8_local _ _,
   by decide +kernel, by decide, ⟨4,.load,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip207004 : PrepCert.Site 0x207004 (Direct.Form.jcc 4 0xb) :=
  ⟨PrepCert.Form.jcc_ok _ _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip207006 : PrepCert.Site 0x207006 (Direct.Form.inc64 0x48 0xc0) :=
  ⟨PrepCert.Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip207009 : PrepCert.Site 0x207009 (Direct.Form.cmp64 0x48 0xc6) :=
  ⟨PrepCert.Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20700c : PrepCert.Site 0x20700c (Direct.Form.jcc 5 0xf2) :=
  ⟨PrepCert.Form.jcc_ok _ _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip207011 : PrepCert.Site 0x207011 (PrepCert.Form.pop 0x5d) :=
  ⟨PrepCert.Form.pop_ok _ (by decide),
   PrepCert.Form.pop_local _,
   by decide +kernel, by decide, ⟨1,.load,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip207012 : PrepCert.Site 0x207012 (PrepCert.Form.ret) :=
  ⟨PrepCert.Form.ret_ok,
   PrepCert.Form.ret_local,
   by decide +kernel, by decide, ⟨1,.load,fun _ => true,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20a93d : PrepCert.Site 0x20a93d (Direct.Form.imm32 0xbe 0x100) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨5,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20a942 : PrepCert.Site 0x20a942 (Direct.Form.move 0x48 0xdf) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20a945 : PrepCert.Site 0x20a945 (PrepCert.Form.call 0xffffc6a6) :=
  ⟨PrepCert.Form.call_ok _,
   PrepCert.Form.call_local _,
   by decide +kernel, by decide, ⟨5,.push,fun _ => true,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20a94a : PrepCert.Site 0x20a94a (Direct.Form.move 0x49 0xc6) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20a94d : PrepCert.Site 0x20a94d (Direct.Form.signed32 0x48 0xc0 0xffffffff) :=
  ⟨PrepCert.Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨7,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

end Kernel.Proofs.Direct.PrepParams
