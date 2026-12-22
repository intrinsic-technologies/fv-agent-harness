import Kernel.Proofs.PrepMapLift
import Kernel.Proofs.PrepCertMemory
import Kernel.Proofs.PrepParamsByteLift

namespace Kernel.Proofs.Direct.PrepMap.Safe
open X86Proofs
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3100000

theorem ip20ae70 : PrepCert.Site 0x20ae70 (PrepCert.Form.push 0x55) :=
  ⟨PrepCert.Form.push_ok _ (by decide),
    PrepCert.Form.push_local _,by decide +kernel,by decide,
    ⟨1,.push,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae71 : PrepCert.Site 0x20ae71 (Form.move 0x48 0xe5) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae74 : PrepCert.Site 0x20ae74 (Form.xor32 0xc0) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae76 : PrepCert.Site 0x20ae76 (test32 0xf6) :=
  ⟨test32_prep _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae78 : PrepCert.Site 0x20ae78 (Form.jcc 4 0x3d) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae7a : PrepCert.Site 0x20ae7a (lea32 1 (.base 7 (.d32 0xc0000000))) :=
  ⟨lea32_prep _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae80 : PrepCert.Site 0x20ae80 (cmpImm32 0xf9 0xc0001000) :=
  ⟨cmpImm32_prep _ _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae86 : PrepCert.Site 0x20ae86 (Form.jcc 2 0x2f) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae88 : PrepCert.Site 0x20ae88 (Form.imm32 0xb9 0x40000000) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae8d : PrepCert.Site 0x20ae8d (sub32 0xf9) :=
  ⟨sub32_prep _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae8f : PrepCert.Site 0x20ae8f (cmpReg32 0xf1) :=
  ⟨cmpReg32_prep _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae91 : PrepCert.Site 0x20ae91 (Form.jcc 2 0x24) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae93 : PrepCert.Site 0x20ae93 (add32 0xfe) :=
  ⟨add32_prep _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae95 : PrepCert.Site 0x20ae95 (PrepCert.Form.store32 7 (.base 2 .none)) :=
  ⟨PrepCert.Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.store32_local _ _,by decide +kernel,by decide,
    ⟨2,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae97 : PrepCert.Site 0x20ae97 (PrepCert.Form.store32 6 (.base 2 (.d8 4))) :=
  ⟨PrepCert.Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.store32_local _ _,by decide +kernel,by decide,
    ⟨3,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae9a : PrepCert.Site 0x20ae9a (Form.imm32 0xb8 1) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae9f : PrepCert.Site 0x20ae9f (cmpImm32 0xfe 0x9e001) :=
  ⟨cmpImm32_prep _ _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aea5 : PrepCert.Site 0x20aea5 (Form.jcc 2 0x10) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aea7 : PrepCert.Site 0x20aea7 (cmpImm32 0xff 0x100000) :=
  ⟨cmpImm32_prep _ _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aead : PrepCert.Site 0x20aead (Form.jcc 2 0xa) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aeaf : PrepCert.Site 0x20aeaf (cmpImm32 0xfe 0x200001) :=
  ⟨cmpImm32_prep _ _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aeb5 : PrepCert.Site 0x20aeb5 (Form.jcc 3 2) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 3 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aeb7 : PrepCert.Site 0x20aeb7 (PrepCert.Form.pop 0x5d) :=
  ⟨PrepCert.Form.pop_ok _ (by decide),
    PrepCert.Form.pop_local _,by decide +kernel,by decide,
    ⟨1,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aeb8 : PrepCert.Site 0x20aeb8 (PrepCert.Form.ret) :=
  ⟨PrepCert.Form.ret_ok,
    PrepCert.Form.ret_local,by decide +kernel,by decide,
    ⟨1,.load,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aeb9 : PrepCert.Site 0x20aeb9 (Form.move32 0xf9) :=
  ⟨PrepCert.Form.move32_ok _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aebb : PrepCert.Site 0x20aebb (Form.cmpImm32 0x48 0xf9 0x62b000) :=
  ⟨PrepCert.Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨7,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aec2 : PrepCert.Site 0x20aec2 (Form.jcc 2 8) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aec4 : PrepCert.Site 0x20aec4 (cmpImm32 0xfe 0x1200001) :=
  ⟨cmpImm32_prep _ _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aeca : PrepCert.Site 0x20aeca (Form.jcc 2 0xeb) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aecc : PrepCert.Site 0x20aecc (Form.xor32 0xc0) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aece : PrepCert.Site 0x20aece (cmpImm32 0xff 0x21a00000) :=
  ⟨cmpImm32_prep _ _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aed4 : PrepCert.Site 0x20aed4 (PrepCert.Form.setByte 3 0xc0) :=
  ⟨PrepParams.RegStep.prep (PrepCert.Form.setByte_raw 3 0xc0 rfl (by decide)),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aed7 : PrepCert.Site 0x20aed7 (PrepCert.Form.pop 0x5d) :=
  ⟨PrepCert.Form.pop_ok _ (by decide),
    PrepCert.Form.pop_local _,by decide +kernel,by decide,
    ⟨1,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aed8 : PrepCert.Site 0x20aed8 (PrepCert.Form.ret) :=
  ⟨PrepCert.Form.ret_ok,
    PrepCert.Form.ret_local,by decide +kernel,by decide,
    ⟨1,.load,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

end Kernel.Proofs.Direct.PrepMap.Safe
