import Kernel.Proofs.PrepParamsByteLift
import Kernel.Proofs.PrepCertMemory
import Kernel.Proofs.PrepCertExtra
import Kernel.Proofs.PrepQuietNear
import Kernel.Proofs.PrepMapLift

namespace Kernel.Proofs.Direct.PrepParams
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem ip20b0a2 : PrepCert.Site 0x20b0a2 (PrepCert.Form.store64 0x4c 4 (.base 3 (.d8 0x20))) :=
  ⟨PrepCert.Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   PrepCert.Form.store64_local _ _ _,
   by decide +kernel, by decide, ⟨4,.store,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b0a6 : PrepCert.Site 0x20b0a6 (Direct.Form.imm32 0xb8 1) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨5,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b0ab : PrepCert.Site 0x20b0ab (PrepCert.Form.pop 0x5b) :=
  ⟨PrepCert.Form.pop_ok _ (by decide),
   PrepCert.Form.pop_local _,
   by decide +kernel, by decide, ⟨1,.load,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b0ac : PrepCert.Site 0x20b0ac (PrepCert.Form.popX 0x41 0x5c) :=
  ⟨PrepCert.Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide),
   PrepCert.Form.popX_local _ _,
   by decide +kernel, by decide, ⟨2,.load,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b0ae : PrepCert.Site 0x20b0ae (PrepCert.Form.popX 0x41 0x5e) :=
  ⟨PrepCert.Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide),
   PrepCert.Form.popX_local _ _,
   by decide +kernel, by decide, ⟨2,.load,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b0b0 : PrepCert.Site 0x20b0b0 (PrepCert.Form.popX 0x41 0x5f) :=
  ⟨PrepCert.Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide),
   PrepCert.Form.popX_local _ _,
   by decide +kernel, by decide, ⟨2,.load,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b0b2 : PrepCert.Site 0x20b0b2 (PrepCert.Form.pop 0x5d) :=
  ⟨PrepCert.Form.pop_ok _ (by decide),
   PrepCert.Form.pop_local _,
   by decide +kernel, by decide, ⟨1,.load,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b0b3 : PrepCert.Site 0x20b0b3 (PrepCert.Form.ret) :=
  ⟨PrepCert.Form.ret_ok,
   PrepCert.Form.ret_local,
   by decide +kernel, by decide, ⟨1,.load,fun _ => true,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20a954 : PrepCert.Site 0x20a954 (PrepMap.cmpImm32X 0x41 0xfe 0x100) :=
  ⟨PrepMap.cmpImm32X_prep _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨7,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20a95b : PrepCert.Site 0x20a95b (PrepCert.Form.jccNear 4 0x177) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
   PrepCert.Form.jccNear_local _ _,
   by decide +kernel, by decide, ⟨6,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20a961 : PrepCert.Site 0x20a961 (Direct.Form.lea 0x48 7 (.base 5 (.d32 0xffffff08))) :=
  ⟨PrepCert.Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨7,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20a968 : PrepCert.Site 0x20a968 (Direct.Form.move 0x48 0xde) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20a96b : PrepCert.Site 0x20a96b (PrepCert.Form.move32X 0x44 0xf2) :=
  ⟨PrepCert.Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20a96e : PrepCert.Site 0x20a96e (PrepCert.Form.call 0x56d) :=
  ⟨PrepCert.Form.call_ok _,
   PrepCert.Form.call_local _,
   by decide +kernel, by decide, ⟨5,.push,fun _ => true,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20a973 : PrepCert.Site 0x20a973 (Direct.Form.move32 0xc1) :=
  ⟨PrepCert.Form.move32_ok _ rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20a975 : PrepCert.Site 0x20a975 (Direct.Form.signed32 0x48 0xc0 0xffffffff) :=
  ⟨PrepCert.Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨7,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20a97c : PrepCert.Site 0x20a97c (PrepMap.test32 0xc9) :=
  ⟨PrepMap.test32_prep _ rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20a97e : PrepCert.Site 0x20a97e (PrepCert.Form.jccNear 4 0x154) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
   PrepCert.Form.jccNear_local _ _,
   by decide +kernel, by decide, ⟨6,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

end Kernel.Proofs.Direct.PrepParams
