import Kernel.Proofs.PrepParamsByteLift
import Kernel.Proofs.PrepCertMemory
import Kernel.Proofs.PrepCertExtra
import Kernel.Proofs.PrepQuietNear
import Kernel.Proofs.PrepCopyHigh
import Kernel.Proofs.PrepMapLift

namespace Kernel.Proofs.Direct.PrepParams
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem ip20aee0 : PrepCert.Site 0x20aee0 (PrepCert.Form.push 0x55) :=
  ⟨PrepCert.Form.push_ok _ (by decide),
   PrepCert.Form.push_local _,
   by decide +kernel, by decide, ⟨1,.push,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20aee1 : PrepCert.Site 0x20aee1 (Direct.Form.move 0x48 0xe5) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20aee4 : PrepCert.Site 0x20aee4 (PrepCert.Form.pushX 0x41 0x57) :=
  ⟨PrepCert.Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide),
   PrepCert.Form.pushX_local _ _,
   by decide +kernel, by decide, ⟨2,.push,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20aee6 : PrepCert.Site 0x20aee6 (PrepCert.Form.pushX 0x41 0x56) :=
  ⟨PrepCert.Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide),
   PrepCert.Form.pushX_local _ _,
   by decide +kernel, by decide, ⟨2,.push,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20aee8 : PrepCert.Site 0x20aee8 (PrepCert.Form.pushX 0x41 0x54) :=
  ⟨PrepCert.Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide),
   PrepCert.Form.pushX_local _ _,
   by decide +kernel, by decide, ⟨2,.push,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20aeea : PrepCert.Site 0x20aeea (PrepCert.Form.push 0x53) :=
  ⟨PrepCert.Form.push_ok _ (by decide),
   PrepCert.Form.push_local _,
   by decide +kernel, by decide, ⟨1,.push,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20aeeb : PrepCert.Site 0x20aeeb (PrepCert.Form.move32X 0x41 0xd7) :=
  ⟨PrepCert.Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20aeee : PrepCert.Site 0x20aeee (Direct.Form.move 0x49 0xf6) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20aef1 : PrepCert.Site 0x20aef1 (Direct.Form.move 0x48 0xfb) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20aef4 : PrepCert.Site 0x20aef4 (Direct.Form.cmp32 0xfa 0x11) :=
  ⟨PrepCert.Form.cmp32_ok _ _ rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20aef7 : PrepCert.Site 0x20aef7 (Direct.Form.jcc 2 0x16) :=
  ⟨PrepCert.Form.jcc_ok _ _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20aef9 : PrepCert.Site 0x20aef9 (Direct.Form.imm32 0xbe 0x20c3de) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨5,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20aefe : PrepCert.Site 0x20aefe (Direct.Form.imm32 0xba 0x11) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨5,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af03 : PrepCert.Site 0x20af03 (Direct.Form.move 0x4c 0xf7) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af06 : PrepCert.Site 0x20af06 (PrepCert.Form.call 0xffffc005) :=
  ⟨PrepCert.Form.call_ok _,
   PrepCert.Form.call_local _,
   by decide +kernel, by decide, ⟨5,.push,fun _ => true,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af0b : PrepCert.Site 0x20af0b (PrepMap.test32 0xc0) :=
  ⟨PrepMap.test32_prep _ rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af0d : PrepCert.Site 0x20af0d (Direct.Form.jcc 4 0x26) :=
  ⟨PrepCert.Form.jcc_ok _ _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af0f : PrepCert.Site 0x20af0f (PrepCert.Form.cmp32X 0x41 0xff 0xd) :=
  ⟨PrepCert.Form.cmp32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨4,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af13 : PrepCert.Site 0x20af13 (Direct.Form.jcc 2 0x2e) :=
  ⟨PrepCert.Form.jcc_ok _ _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af15 : PrepCert.Site 0x20af15 (Direct.Form.imm32 0xbe 0x20c48a) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨5,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af1a : PrepCert.Site 0x20af1a (Direct.Form.imm32 0xba 0xd) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨5,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af1f : PrepCert.Site 0x20af1f (Direct.Form.move 0x4c 0xf7) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af22 : PrepCert.Site 0x20af22 (PrepCert.Form.call 0xffffbfe9) :=
  ⟨PrepCert.Form.call_ok _,
   PrepCert.Form.call_local _,
   by decide +kernel, by decide, ⟨5,.push,fun _ => true,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af27 : PrepCert.Site 0x20af27 (PrepMap.test32 0xc0) :=
  ⟨PrepMap.test32_prep _ rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af29 : PrepCert.Site 0x20af29 (Direct.Form.jcc 5 0x18) :=
  ⟨PrepCert.Form.jcc_ok _ _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af2b : PrepCert.Site 0x20af2b (Direct.Form.add8 0x49 0xc6 0xd) :=
  ⟨PrepCert.Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨4,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af2f : PrepCert.Site 0x20af2f (PrepCert.Form.add32Imm8X 0x41 0xc7 0xf3) :=
  ⟨PrepCert.Form.add32Imm8X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨4,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af33 : PrepCert.Site 0x20af33 (Direct.Form.jmp8 0xe) :=
  ⟨PrepCert.Form.jmp8_ok _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun _ => true,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af35 : PrepCert.Site 0x20af35 (Direct.Form.add8 0x49 0xc6 0x11) :=
  ⟨PrepCert.Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨4,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af39 : PrepCert.Site 0x20af39 (PrepCert.Form.add32Imm8X 0x41 0xc7 0xef) :=
  ⟨PrepCert.Form.add32Imm8X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨4,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af3d : PrepCert.Site 0x20af3d (PrepCert.Form.cmp32X 0x41 0xff 0xd) :=
  ⟨PrepCert.Form.cmp32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨4,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af41 : PrepCert.Site 0x20af41 (Direct.Form.jcc 3 0xd2) :=
  ⟨PrepCert.Form.jcc_ok _ _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun f => condHolds 3 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af43 : PrepCert.Site 0x20af43 (PrepCert.Form.xor32X 0x45 0xe4) :=
  ⟨PrepCert.Form.xor32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af46 : PrepCert.Site 0x20af46 (PrepCert.Form.cmp32X 0x41 0xff 6) :=
  ⟨PrepCert.Form.cmp32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨4,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af4a : PrepCert.Site 0x20af4a (PrepCert.Form.jccNear 2 0x80) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
   PrepCert.Form.jccNear_local _ _,
   by decide +kernel, by decide, ⟨6,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af50 : PrepCert.Site 0x20af50 (Direct.Form.imm32 0xbe 0x20c4f7) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨5,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af55 : PrepCert.Site 0x20af55 (Direct.Form.imm32 0xba 6) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨5,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af5a : PrepCert.Site 0x20af5a (Direct.Form.move 0x4c 0xf7) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af5d : PrepCert.Site 0x20af5d (PrepCert.Form.call 0xffffbfae) :=
  ⟨PrepCert.Form.call_ok _,
   PrepCert.Form.call_local _,
   by decide +kernel, by decide, ⟨5,.push,fun _ => true,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af62 : PrepCert.Site 0x20af62 (PrepMap.test32 0xc0) :=
  ⟨PrepMap.test32_prep _ rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af64 : PrepCert.Site 0x20af64 (Direct.Form.jcc 4 5) :=
  ⟨PrepCert.Form.jcc_ok _ _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af66 : PrepCert.Site 0x20af66 (PrepCert.Form.xor32X 0x45 0xe4) :=
  ⟨PrepCert.Form.xor32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af69 : PrepCert.Site 0x20af69 (Direct.Form.jmp8 0x65) :=
  ⟨PrepCert.Form.jmp8_ok _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun _ => true,rfl⟩, by prep_upper, by prep_df⟩

end Kernel.Proofs.Direct.PrepParams
