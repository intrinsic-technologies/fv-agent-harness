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

theorem ip20af6b : PrepCert.Site 0x20af6b (Direct.Form.imm32 0xb8 6) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨5,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af70 : PrepCert.Site 0x20af70 (Direct.Form.imm64 0x48 0xb9 0x1999999999999999) :=
  ⟨PrepCert.Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨10,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af7a : PrepCert.Site 0x20af7a (PrepCert.Form.xor32X 0x45 0xe4) :=
  ⟨PrepCert.Form.xor32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af7d : PrepCert.Site 0x20af7d (Direct.Form.jmp8 7) :=
  ⟨PrepCert.Form.jmp8_ok _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun _ => true,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af86 : PrepCert.Site 0x20af86 (PrepMap.cmpReg32X 0x44 0xf8) :=
  ⟨PrepMap.cmpReg32X_prep _ _ (by unfold RexNoWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af89 : PrepCert.Site 0x20af89 (Direct.Form.jcc 3 0x30) :=
  ⟨PrepCert.Form.jcc_ok _ _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun f => condHolds 3 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af8b : PrepCert.Site 0x20af8b (Direct.Form.move32 0xc2) :=
  ⟨PrepCert.Form.move32_ok _ rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af8d : PrepCert.Site 0x20af8d (PrepCert.Form.read8X 0x41 2 (.sib 14 (some 2) 0 .none)) :=
  ⟨PrepCert.Form.read8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   PrepCert.Form.read8X_local _ _ _,
   by decide +kernel, by decide, ⟨5,.load,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af92 : PrepCert.Site 0x20af92 (PrepCert.Form.addByte 0xc2 0xd0) :=
  ⟨RegStep.prep (PrepCert.Form.addByte_raw _ _ rfl rfl (by decide)),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af95 : PrepCert.Site 0x20af95 (PrepCert.Form.cmpByte 0xfa 9) :=
  ⟨RegStep.prep (PrepCert.Form.cmpByte_raw _ _ rfl rfl (by decide)),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af98 : PrepCert.Site 0x20af98 (Direct.Form.jcc 7 0x21) :=
  ⟨PrepCert.Form.jcc_ok _ _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun f => condHolds 7 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af9a : PrepCert.Site 0x20af9a (Direct.Form.cmp64 0x49 0xcc) :=
  ⟨PrepCert.Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af9d : PrepCert.Site 0x20af9d (Direct.Form.jcc 7 0xe1) :=
  ⟨PrepCert.Form.jcc_ok _ _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun f => condHolds 7 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20af9f : PrepCert.Site 0x20af9f (PrepCert.Form.extendByte 0xd2) :=
  ⟨RegStep.prep (PrepCert.Form.extendByte_raw _ rfl (by decide)),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20afa2 : PrepCert.Site 0x20afa2 (Direct.Form.jcc 5 5) :=
  ⟨PrepCert.Form.jcc_ok _ _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20afa4 : PrepCert.Site 0x20afa4 (PrepCert.Form.cmpByte 0xfa 5) :=
  ⟨RegStep.prep (PrepCert.Form.cmpByte_raw _ _ rfl rfl (by decide)),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20afa7 : PrepCert.Site 0x20afa7 (Direct.Form.jcc 7 0xd7) :=
  ⟨PrepCert.Form.jcc_ok _ _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun f => condHolds 7 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20afa9 : PrepCert.Site 0x20afa9 (Direct.Form.lea 0x4b 6 (.sib 12 (some 12) 2 .none)) :=
  ⟨PrepCert.Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨4,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20afad : PrepCert.Site 0x20afad (Direct.Form.lea 0x4c 4 (.sib 2 (some 6) 1 .none)) :=
  ⟨PrepCert.Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨4,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20afb1 : PrepCert.Site 0x20afb1 (Direct.Form.inc32 0xc0) :=
  ⟨PrepCert.Form.inc32_ok _ rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20afb3 : PrepCert.Site 0x20afb3 (PrepCert.Form.immByte 0xb2 1) :=
  ⟨RegStep.prep (PrepCert.Form.immByte_raw _ _ (by decide) (by decide)),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20afb5 : PrepCert.Site 0x20afb5 (PrepCert.Form.testBytes 0xd2) :=
  ⟨RegStep.prep (PrepCert.Form.testBytes_raw _ rfl (by decide) (by decide)),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20afb7 : PrepCert.Site 0x20afb7 (Direct.Form.jcc 5 0xcd) :=
  ⟨PrepCert.Form.jcc_ok _ _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20afbb : PrepCert.Site 0x20afbb (Direct.Form.cmp32 0xf8 6) :=
  ⟨PrepCert.Form.cmp32_ok _ _ rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20afbe : PrepCert.Site 0x20afbe (PrepCert.Form.jccNear 5 0xf0) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
   PrepCert.Form.jccNear_local _ _,
   by decide +kernel, by decide, ⟨6,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20afc6 : PrepCert.Site 0x20afc6 (Direct.Form.xor32 0xc0) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20afc8 : PrepCert.Site 0x20afc8 (PrepCert.Form.testBytes 0xc9) :=
  ⟨RegStep.prep (PrepCert.Form.testBytes_raw _ rfl (by decide) (by decide)),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20afca : PrepCert.Site 0x20afca (PrepCert.Form.jccNear 4 0xdb) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
   PrepCert.Form.jccNear_local _ _,
   by decide +kernel, by decide, ⟨6,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b0b4 : PrepCert.Site 0x20b0b4 (Direct.Form.cmp32 0xf8 8) :=
  ⟨PrepCert.Form.cmp32_ok _ _ rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b0b7 : PrepCert.Site 0x20b0b7 (Direct.Form.jcc 2 0x17) :=
  ⟨PrepCert.Form.jcc_ok _ _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b0b9 : PrepCert.Site 0x20b0b9 (Direct.Form.xor32 0xc9) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.bits 1,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b0bb : PrepCert.Site 0x20b0bb (PrepMap.cmpReg32X 0x44 0xf8) :=
  ⟨PrepMap.cmpReg32X_prep _ _ (by unfold RexNoWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b0be : PrepCert.Site 0x20b0be (PrepCert.Form.jccNear 4 0xffffff02) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
   PrepCert.Form.jccNear_local _ _,
   by decide +kernel, by decide, ⟨6,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b0c4 : PrepCert.Site 0x20b0c4 (PrepCert.Form.cmpMemImm8X 0x41 (.base 14 (.d8 6)) 0x30) :=
  ⟨PrepCert.Form.cmpMemImm8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   PrepCert.Form.cmpMemImm8X_local _ _ _,
   by decide +kernel, by decide, ⟨5,.load,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b0c9 : PrepCert.Site 0x20b0c9 (Direct.Form.jcc 5 0xe) :=
  ⟨PrepCert.Form.jcc_ok _ _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b0d0 : PrepCert.Site 0x20b0d0 (PrepMap.cmpReg32X 0x44 0xf8) :=
  ⟨PrepMap.cmpReg32X_prep _ _ (by unfold RexNoWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b0d3 : PrepCert.Site 0x20b0d3 (PrepCert.Form.jccNear 4 0xfffffeeb) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
   PrepCert.Form.jccNear_local _ _,
   by decide +kernel, by decide, ⟨6,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b0d9 : PrepCert.Site 0x20b0d9 (Direct.Form.move32 0xc1) :=
  ⟨PrepCert.Form.move32_ok _ rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b0db : PrepCert.Site 0x20b0db (PrepCert.Form.cmpMemImm8X 0x41 (.sib 14 (some 1) 0 .none) 0x20) :=
  ⟨PrepCert.Form.cmpMemImm8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   PrepCert.Form.cmpMemImm8X_local _ _ _,
   by decide +kernel, by decide, ⟨5,.load,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b0e0 : PrepCert.Site 0x20b0e0 (PrepCert.Form.jccNear 5 0xfffffede) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
   PrepCert.Form.jccNear_local _ _,
   by decide +kernel, by decide, ⟨6,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b0e6 : PrepCert.Site 0x20b0e6 (Direct.Form.inc32 0xc0) :=
  ⟨PrepCert.Form.inc32_ok _ rfl rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b0e8 : PrepCert.Site 0x20b0e8 (Direct.Form.add64 0x49 0xc6) :=
  ⟨PrepCert.Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b0eb : PrepCert.Site 0x20b0eb (PrepMap.sub32X 0x41 0xc7) :=
  ⟨PrepMap.sub32X_prep _ _ (by unfold RexNoWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨3,.bits 0,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b0ee : PrepCert.Site 0x20b0ee (PrepCert.Form.immByte 0xb1 1) :=
  ⟨RegStep.prep (PrepCert.Form.immByte_raw _ _ (by decide) (by decide)),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel, by decide, ⟨2,.pure,fun _ => false,rfl⟩, by prep_upper, by prep_df⟩

theorem ip20b0f0 : PrepCert.Site 0x20b0f0 (PrepCert.Form.jmpNear 0xfffffed1) :=
  ⟨PrepCert.Form.jmpNear_ok _,
   PrepCert.Form.jmpNear_local _,
   by decide +kernel, by decide, ⟨5,.pure,fun _ => true,rfl⟩, by prep_upper, by prep_df⟩

end Kernel.Proofs.Direct.PrepParams
