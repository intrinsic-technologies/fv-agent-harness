import Kernel.Proofs.PrepCert
import Kernel.Proofs.PrepMapLift
import Kernel.Proofs.PrepQuietNear
import Kernel.Proofs.PrepMapBytes
import Kernel.Proofs.PrepParamsByteLift
import Kernel.Proofs.PrepCopyHigh

namespace Kernel.Proofs.Direct.PrepMap
open X86Proofs
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3100000

theorem ip20a61c : PrepCert.Site 0x20a61c (PrepCert.Form.setByte 4 0xc1) :=
  ⟨PrepParams.RegStep.prep (PrepCert.Form.setByte_raw _ _ rfl (by decide)),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a623 : PrepCert.Site 0x20a623 (PrepCert.Form.setByteX 0x40 4 0xc6) :=
  ⟨PrepParams.RegStep.prep (PrepCert.Form.setByteX_raw _ _ _ (by unfold RexPrefix; decide) rfl),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a627 : PrepCert.Site 0x20a627 (PrepCert.Form.orBytesX 0x44 0xc9) :=
  ⟨PrepParams.RegStep.prep (PrepCert.Form.orBytesX_raw _ _ (by unfold RexPrefix; decide) rfl),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a62a : PrepCert.Site 0x20a62a (PrepCert.Form.orBytesX 0x40 0xf1) :=
  ⟨PrepParams.RegStep.prep (PrepCert.Form.orBytesX_raw _ _ (by unfold RexPrefix; decide) rfl),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a62d : PrepCert.Site 0x20a62d (PrepCert.Form.load64 0x48 6 (.base 5 (.d8 0xc0))) :=
  ⟨PrepCert.Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load64_local _ _ _,by decide +kernel,by decide,
    ⟨4,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a631 : PrepCert.Site 0x20a631 (Form.xor32 0xff) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a633 : PrepCert.Site 0x20a633 (PrepCert.Form.load64 0x4c 1 (.base 5 (.d8 0xa8))) :=
  ⟨PrepCert.Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load64_local _ _ _,by decide +kernel,by decide,
    ⟨4,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a637 : PrepCert.Site 0x20a637 (PrepCert.Form.load64 0x4c 0 (.base 5 (.d8 0xb0))) :=
  ⟨PrepCert.Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load64_local _ _ _,by decide +kernel,by decide,
    ⟨4,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a63b : PrepCert.Site 0x20a63b (PrepCert.Form.load64 0x4c 2 (.base 5 (.d8 0xb8))) :=
  ⟨PrepCert.Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load64_local _ _ _,by decide +kernel,by decide,
    ⟨4,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a63f : PrepCert.Site 0x20a63f (Form.jmp8 0x5b) :=
  ⟨PrepCert.Form.jmp8_ok _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a69c : PrepCert.Site 0x20a69c (PrepCert.Form.testByte 0xc1 1) :=
  ⟨PrepParams.RegStep.prep (PrepCert.Form.testByte_raw _ _ rfl rfl (by decide)),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a69f : PrepCert.Site 0x20a69f (Form.jcc 5 0x25) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a6a1 : PrepCert.Site 0x20a6a1 (test32Imm32X 0x41 0xc1 0xfff00000) :=
  ⟨test32Imm32X_prep _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨7,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a6a8 : PrepCert.Site 0x20a6a8 (Form.jcc 5 5) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a6aa : PrepCert.Site 0x20a6aa (Form.cmp64 0x49 0xf0) :=
  ⟨PrepCert.Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a6ad : PrepCert.Site 0x20a6ad (Form.jcc 7 0x17) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 7 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a6af : PrepCert.Site 0x20a6af (Form.imm32 0xbf 1) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a6b4 : PrepCert.Site 0x20a6b4 (cmpImm32X 0x41 0xfa 0xfffff) :=
  ⟨cmpImm32X_prep _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨7,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a6bb : PrepCert.Site 0x20a6bb (Form.jcc 7 9) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 7 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a6bd : PrepCert.Site 0x20a6bd (Form.xor32 0xff) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a6bf : PrepCert.Site 0x20a6bf (Form.cmp64 0x48 0xf2) :=
  ⟨PrepCert.Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a6c2 : PrepCert.Site 0x20a6c2 (PrepCert.Form.setByteX 0x40 6 0xc7) :=
  ⟨PrepParams.RegStep.prep (PrepCert.Form.setByteX_raw _ _ _ (by unfold RexPrefix; decide) rfl),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a6c6 : PrepCert.Site 0x20a6c6 (test32 0xff) :=
  ⟨test32_prep _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a6c8 : PrepCert.Site 0x20a6c8 (PrepCert.Form.jccNear 4 0x40a) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

end Kernel.Proofs.Direct.PrepMap
