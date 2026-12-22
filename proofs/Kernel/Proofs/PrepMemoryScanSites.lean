import Kernel.Proofs.PrepCert
import Kernel.Proofs.PrepMapLift
import Kernel.Proofs.PrepQuietNear
import Kernel.Proofs.PrepCopyHigh
import Kernel.Proofs.PrepMemoryForms

namespace Kernel.Proofs.Direct.PrepMemory
open X86Proofs PrepMap
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip20a9e1 : PrepCert.Site 0x20a9e1 (Form.inc64 0x49 0xc7) :=
  ⟨PrepCert.Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a9e4 : PrepCert.Site 0x20a9e4 (Form.add8 0x49 0xc4 8) :=
  ⟨PrepCert.Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a9e8 : PrepCert.Site 0x20a9e8 (Form.cmp64 0x4c 0xe2) :=
  ⟨PrepCert.Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a9eb : PrepCert.Site 0x20a9eb (PrepCert.Form.jccNear 4 0xf9) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a9f1 : PrepCert.Site 0x20a9f1 (PrepCert.Form.load32X 0x42 3 (.sib 1 (some 12) 1 .none)) :=
  ⟨PrepCert.Form.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32X_local _ _ _,by decide +kernel,by decide,
    ⟨4,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a9f5 : PrepCert.Site 0x20a9f5 (PrepCert.Form.load32X 0x46 5 (.sib 1 (some 12) 1 (.d8 4))) :=
  ⟨PrepCert.Form.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32X_local _ _ _,by decide +kernel,by decide,
    ⟨5,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a9fa : PrepCert.Site 0x20a9fa (cmpReg32X 0x41 0xdd) :=
  ⟨cmpReg32X_prep _ _ (by unfold RexNoWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a9fd : PrepCert.Site 0x20a9fd (Form.jcc 5 0x22) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a9ff : PrepCert.Site 0x20a9ff (PrepCert.Form.cmp32X 0x41 0xff 2) :=
  ⟨PrepCert.Form.cmp32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨4,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa03 : PrepCert.Site 0x20aa03 (Form.jcc 4 6) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa0b : PrepCert.Site 0x20aa0b (PrepCert.Form.storeImm 0x4a (.sib 5 (some 12) 0 (.d32 0xffffff60)) 0) :=
  ⟨PrepCert.Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.storeImm_local _ _ _,by decide +kernel,by decide,
    ⟨12,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa17 : PrepCert.Site 0x20aa17 (Form.imm32 0xbf 7) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa1c : PrepCert.Site 0x20aa1c (PrepCert.Form.jmpNear 0x9f) :=
  ⟨PrepCert.Form.jmpNear_ok _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨5,.pure,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa21 : PrepCert.Site 0x20aa21 (Form.imm32 0xb8 0x800000) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa26 : PrepCert.Site 0x20aa26 (Form.compare8 0x49 0xfc 0x10) :=
  ⟨PrepCert.Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa2a : PrepCert.Site 0x20aa2a (Form.jcc 4 0xc) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa2c : PrepCert.Site 0x20aa2c (Form.imm32 0xb8 0x180000) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa31 : PrepCert.Site 0x20aa31 (Form.jmp8 0x5) :=
  ⟨PrepCert.Form.jmp8_ok _,PrepCert.Form.jmp8_local _,by decide +kernel,by decide,
    ⟨2,.pure,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa38 : PrepCert.Site 0x20aa38 (Form.imm32 0xbf 1) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa3d : PrepCert.Site 0x20aa3d (cmpImm32 0xfb 0x100000) :=
  ⟨cmpImm32_prep _ _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa43 : PrepCert.Site 0x20aa43 (Form.jcc 2 0x7b) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa45 : PrepCert.Site 0x20aa45 (PrepCert.Form.move32X 0x45 0xee) :=
  ⟨PrepCert.Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa48 : PrepCert.Site 0x20aa48 (sub32X 0x41 0xde) :=
  ⟨sub32X_prep _ _ (by unfold RexNoWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa4b : PrepCert.Site 0x20aa4b (Form.jcc 6 0x73) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 6 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa4d : PrepCert.Site 0x20aa4d (cmpReg32X 0x41 0xc6) :=
  ⟨cmpReg32X_prep _ _ (by unfold RexNoWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa50 : PrepCert.Site 0x20aa50 (Form.jcc 7 0x6e) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 7 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa52 : PrepCert.Site 0x20aa52 (Form.lea 0x48 0 (.base 5 (.d32 0xffffff60))) :=
  ⟨PrepCert.Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨7,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa59 : PrepCert.Site 0x20aa59 (Form.lea 0x4a 2 (.sib 0 (some 12) 0 .none)) :=
  ⟨PrepCert.Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa5d : PrepCert.Site 0x20aa5d (Form.move32 0xdf) :=
  ⟨PrepCert.Form.move32_ok _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa5f : PrepCert.Site 0x20aa5f (PrepCert.Form.move32X 0x44 0xf6) :=
  ⟨PrepCert.Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa62 : PrepCert.Site 0x20aa62 (PrepCert.Form.call 0x409) :=
  ⟨PrepCert.Form.call_ok _,
    PrepCert.Form.call_local _,by decide +kernel,by decide,
    ⟨5,.push,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa67 : PrepCert.Site 0x20aa67 (test32 0xc0) :=
  ⟨test32_prep _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa69 : PrepCert.Site 0x20aa69 (Form.jcc 4 0x43) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa6b : PrepCert.Site 0x20aa6b (cmpImm32 0xfb 0x803fff) :=
  ⟨cmpImm32_prep _ _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa71 : PrepCert.Site 0x20aa71 (PrepCert.Form.load64 0x48 1 (.base 5 (.d8 0xc8))) :=
  ⟨PrepCert.Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load64_local _ _ _,by decide +kernel,by decide,
    ⟨4,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa75 : PrepCert.Site 0x20aa75 (PrepCert.Form.load64 0x48 2 (.base 5 (.d8 0xd0))) :=
  ⟨PrepCert.Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load64_local _ _ _,by decide +kernel,by decide,
    ⟨4,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa79 : PrepCert.Site 0x20aa79 (Form.imm32 0xbe 0x1000) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa7e : PrepCert.Site 0x20aa7e (Form.imm32 0xbf 1) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa83 : PrepCert.Site 0x20aa83 (Form.jcc 7 9) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 7 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa85 : PrepCert.Site 0x20aa85 (cmpImm32X 0x41 0xfd 0x803000) :=
  ⟨cmpImm32X_prep _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨7,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa8c : PrepCert.Site 0x20aa8c (Form.jcc 7 0x32) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 7 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aa8e : PrepCert.Site 0x20aa8e (Form.jmp8 0x15) :=
  ⟨PrepCert.Form.jmp8_ok _,PrepCert.Form.jmp8_local _,by decide +kernel,by decide,
    ⟨2,.pure,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aaa5 : PrepCert.Site 0x20aaa5 (PrepCert.Form.store32X 0x46 6 (.sib 5 (some 15) 2 (.d8 0x90))) :=
  ⟨PrepCert.Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.store32X_local _ _ _,by decide +kernel,by decide,
    ⟨5,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aaaa : PrepCert.Site 0x20aaaa (Form.xor32 0xff) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aaac : PrepCert.Site 0x20aaac (Form.jmp8 0x12) :=
  ⟨PrepCert.Form.jmp8_ok _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aac0 : PrepCert.Site 0x20aac0 (Form.cmp32 0xff 7) :=
  ⟨PrepCert.Form.cmp32_ok _ _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aac3 : PrepCert.Site 0x20aac3 (PrepCert.Form.jccNear 4 0xffffff18) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aac9 : PrepCert.Site 0x20aac9 (test32 0xff) :=
  ⟨test32_prep _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aacb : PrepCert.Site 0x20aacb (PrepCert.Form.jccNear 4 0xffffff10) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

end Kernel.Proofs.Direct.PrepMemory
