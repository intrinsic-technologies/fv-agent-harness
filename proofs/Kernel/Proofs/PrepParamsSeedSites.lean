import Kernel.Proofs.PrepParamsByteLift
import Kernel.Proofs.PrepCertMemory
import Kernel.Proofs.PrepCertExtra
import Kernel.Proofs.PrepQuietNear
import Kernel.Proofs.PrepCopyHigh
import Kernel.Proofs.PrepMapLift
import Kernel.Proofs.PrepPciForms

namespace Kernel.Proofs.Direct.PrepParams
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem ip20afd0 : PrepCert.Site 0x20afd0 (PrepCert.Form.cmp32X 0x41 0xff 0x45) :=
  ⟨PrepCert.Form.cmp32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨4,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20afd4 : PrepCert.Site 0x20afd4 (PrepCert.Form.jccNear 5 0xbd) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
   PrepCert.Form.jccNear_local _ _,
   by decide +kernel, by decide, ⟨6,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20afda : PrepCert.Site 0x20afda (Direct.Form.imm32 0xbe 0x20c518) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨5,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20afdf : PrepCert.Site 0x20afdf (Direct.Form.imm32 0xba 5) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨5,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20afe4 : PrepCert.Site 0x20afe4 (Direct.Form.move 0x4c 0xf7) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20afe7 : PrepCert.Site 0x20afe7 (PrepCert.Form.call 0xffffbf24) :=
  ⟨PrepCert.Form.call_ok _,
   PrepCert.Form.call_local _,
   by decide +kernel, by decide, ⟨5,.push,fun _ => true,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20afec : PrepCert.Site 0x20afec (Direct.Form.move32 0xc1) :=
  ⟨PrepCert.Form.move32_ok _ rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20afee : PrepCert.Site 0x20afee (Direct.Form.imm32 0xb8 0) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨5,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20aff3 : PrepCert.Site 0x20aff3 (PrepMap.test32 0xc9) :=
  ⟨PrepMap.test32_prep _ rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20aff5 : PrepCert.Site 0x20aff5 (PrepCert.Form.jccNear 5 0xb0) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
   PrepCert.Form.jccNear_local _ _,
   by decide +kernel, by decide, ⟨6,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20affb : PrepCert.Site 0x20affb (Direct.Form.add8 0x49 0xc6 5) :=
  ⟨PrepCert.Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨4,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20afff : PrepCert.Site 0x20afff (Direct.Form.xor32 0xc0) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b001 : PrepCert.Site 0x20b001 (Direct.Form.xor32 0xc9) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b003 : PrepCert.Site 0x20b003 (Direct.Form.nop [0x66,0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨PrepCert.Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨13,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b010 : PrepCert.Site 0x20b010 (Direct.Form.xor32 0xf6) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b012 : PrepCert.Site 0x20b012 (Direct.Form.xor32 0xff) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b014 : PrepCert.Site 0x20b014 (Direct.Form.xor32 0xd2) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b016 : PrepCert.Site 0x20b016 (Direct.Form.jmp8 0x23) :=
  ⟨PrepCert.Form.jmp8_ok _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun _ => true,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b020 : PrepCert.Site 0x20b020 (PrepMap.add32X 0x45 0xc1) :=
  ⟨PrepMap.add32X_prep _ _ (by unfold RexNoWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b023 : PrepCert.Site 0x20b023 (PrepPci.or32X 0x44 0xca) :=
  ⟨PrepPci.or32X_prep _ _ (by unfold RexNoWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b026 : PrepCert.Site 0x20b026 (PrepCert.Form.immByteX 0x41 0xb0 1) :=
  ⟨RegStep.prep (PrepCert.Form.immByteX_raw _ _ _ (by unfold RexPrefix; decide) (by decide)),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b029 : PrepCert.Site 0x20b029 (PrepCert.Form.testBytesX 0x45 0xc0) :=
  ⟨RegStep.prep (PrepCert.Form.testBytesX_raw _ _ (by unfold RexPrefix; decide) rfl),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b02c : PrepCert.Site 0x20b02c (Direct.Form.jcc 4 0x42) :=
  ⟨PrepCert.Form.jcc_ok _ _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b02e : PrepCert.Site 0x20b02e (Direct.Form.inc64 0x48 0xc6) :=
  ⟨PrepCert.Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b031 : PrepCert.Site 0x20b031 (Direct.Form.compare8 0x48 0xfe 1) :=
  ⟨PrepCert.Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨4,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b035 : PrepCert.Site 0x20b035 (PrepCert.Form.setByteX 0x40 5 0xc7) :=
  ⟨RegStep.prep (PrepCert.Form.setByteX_raw _ _ _ (by unfold RexPrefix; decide) rfl),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨4,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b039 : PrepCert.Site 0x20b039 (Direct.Form.jcc 5 0x35) :=
  ⟨PrepCert.Form.jcc_ok _ _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b03b : PrepCert.Site 0x20b03b (PrepCert.Form.read8X 0x45 0 (.sib 14 (some 6) 0 .none)) :=
  ⟨PrepCert.Form.read8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   PrepCert.Form.read8X_local _ _ _,
   by decide +kernel, by decide, ⟨5,.load,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b040 : PrepCert.Site 0x20b040 (PrepPci.shl32 0xe2 4) :=
  ⟨PrepPci.shl32_prep _ _ rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 2,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b043 : PrepCert.Site 0x20b043 (PrepMap.lea32X 0x45 2 (.base 8 (.d8 0xd0))) :=
  ⟨PrepMap.lea32X_prep _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨4,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b047 : PrepCert.Site 0x20b047 (Direct.Form.imm32X 0x41 0xb9 0xffffffd0) :=
  ⟨PrepCert.Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨6,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b04d : PrepCert.Site 0x20b04d (PrepCert.Form.cmpByteX 0x41 0xfa 0xa) :=
  ⟨RegStep.prep (PrepCert.Form.cmpByteX_raw _ _ _ (by unfold RexPrefix; decide) rfl rfl),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨4,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b051 : PrepCert.Site 0x20b051 (Direct.Form.jcc 2 0xcd) :=
  ⟨PrepCert.Form.jcc_ok _ _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b053 : PrepCert.Site 0x20b053 (PrepMap.lea32X 0x45 2 (.base 8 (.d8 0x9f))) :=
  ⟨PrepMap.lea32X_prep _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨4,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b057 : PrepCert.Site 0x20b057 (Direct.Form.imm32X 0x41 0xb9 0xffffffa9) :=
  ⟨PrepCert.Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨6,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b05d : PrepCert.Site 0x20b05d (PrepCert.Form.cmpByteX 0x41 0xfa 5) :=
  ⟨RegStep.prep (PrepCert.Form.cmpByteX_raw _ _ _ (by unfold RexPrefix; decide) rfl rfl),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨4,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b061 : PrepCert.Site 0x20b061 (Direct.Form.jcc 6 0xbd) :=
  ⟨PrepCert.Form.jcc_ok _ _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun f => condHolds 6 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b070 : PrepCert.Site 0x20b070 (PrepCert.Form.testByteX 0x40 0xc7 1) :=
  ⟨RegStep.prep (PrepCert.Form.testByteX_raw _ _ _ (by unfold RexPrefix; decide) rfl rfl),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨4,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b074 : PrepCert.Site 0x20b074 (Direct.Form.jcc 4 0x25) :=
  ⟨PrepCert.Form.jcc_ok _ _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b076 : PrepCert.Site 0x20b076 (PrepCert.Form.store8 2 (.sib 3 (some 0) 0 .none)) :=
  ⟨PrepCert.Form.store8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl (by decide),
   PrepCert.Form.store8_local _ _,
   by decide +kernel, by decide, ⟨3,.store,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b079 : PrepCert.Site 0x20b079 (Direct.Form.compare8 0x48 0xf8 0x1f) :=
  ⟨PrepCert.Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨4,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b07d : PrepCert.Site 0x20b07d (Direct.Form.lea 0x48 2 (.base 0 (.d8 1))) :=
  ⟨PrepCert.Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨4,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b081 : PrepCert.Site 0x20b081 (PrepCert.Form.setByte 3 0xc1) :=
  ⟨RegStep.prep (PrepCert.Form.setByte_raw _ _ rfl (by decide)),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b084 : PrepCert.Site 0x20b084 (Direct.Form.add8 0x49 0xc6 2) :=
  ⟨PrepCert.Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨4,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b088 : PrepCert.Site 0x20b088 (Direct.Form.move 0x48 0xd0) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b08b : PrepCert.Site 0x20b08b (Direct.Form.compare8 0x48 0xfa 0x20) :=
  ⟨PrepCert.Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨4,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b08f : PrepCert.Site 0x20b08f (PrepCert.Form.jccNear 5 0xffffff7b) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
   PrepCert.Form.jccNear_local _ _,
   by decide +kernel, by decide, ⟨6,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b095 : PrepCert.Site 0x20b095 (Direct.Form.jmp8 0xb) :=
  ⟨PrepCert.Form.jmp8_ok _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun _ => true,rfl⟩, by prep_upper, by prep_df⟩

end Kernel.Proofs.Direct.PrepParams
