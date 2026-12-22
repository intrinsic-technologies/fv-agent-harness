import Kernel.Proofs.PrepCertExtra
import Kernel.Proofs.PrepMapLift

namespace Kernel.Proofs.Direct.PrepPci
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem ip20b415 : PrepCert.Site 0x20b415 (Form.imm32 0xbb 0x80300014) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b41a : PrepCert.Site 0x20b41a (Form.xor32 0xc9) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b41c : PrepCert.Site 0x20b41c (Form.move 0x49 0xce) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b41f : PrepCert.Site 0x20b41f (Form.compare8 0x48 0xf9 5) :=
  ⟨PrepCert.Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b423 : PrepCert.Site 0x20b423 (Form.jcc 4 0x27) :=
  ⟨PrepCert.Form.jcc_ok _ _,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b42a : PrepCert.Site 0x20b42a (Form.move32 0xde) :=
  ⟨PrepCert.Form.move32_ok _ rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b43b : PrepCert.Site 0x20b43b (PrepMap.add32Imm8 0xc3 4) :=
  ⟨PrepMap.add32Imm8_prep _ _ rfl rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b43e : PrepCert.Site 0x20b43e (Form.lea 0x49 1 (.base 14 (.d8 1))) :=
  ⟨PrepCert.Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b44a : PrepCert.Site 0x20b44a (Form.jcc 4 0xd0) :=
  ⟨PrepCert.Form.jcc_ok _ _,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b4a3 : PrepCert.Site 0x20b4a3 (Form.imm32 0xbb 0x80300014) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b4a8 : PrepCert.Site 0x20b4a8 (Form.xor32 0xc9) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b4aa : PrepCert.Site 0x20b4aa (Form.move 0x49 0xce) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b4ad : PrepCert.Site 0x20b4ad (Form.compare8 0x48 0xf9 5) :=
  ⟨PrepCert.Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b4b1 : PrepCert.Site 0x20b4b1 (Form.jcc 4 0x27) :=
  ⟨PrepCert.Form.jcc_ok _ _,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b4b8 : PrepCert.Site 0x20b4b8 (Form.move32 0xde) :=
  ⟨PrepCert.Form.move32_ok _ rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b4c9 : PrepCert.Site 0x20b4c9 (PrepMap.add32Imm8 0xc3 4) :=
  ⟨PrepMap.add32Imm8_prep _ _ rfl rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b4cc : PrepCert.Site 0x20b4cc (Form.lea 0x49 1 (.base 14 (.d8 1))) :=
  ⟨PrepCert.Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b4d8 : PrepCert.Site 0x20b4d8 (Form.jcc 4 0xd0) :=
  ⟨PrepCert.Form.jcc_ok _ _,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b53c : PrepCert.Site 0x20b53c (Form.imm32X 0x41 0xbe 0x80300014) :=
  ⟨PrepCert.Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide),PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨6,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b542 : PrepCert.Site 0x20b542 (Form.xor32 0xc9) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b544 : PrepCert.Site 0x20b544 (Form.move 0x49 0xcc) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b547 : PrepCert.Site 0x20b547 (Form.compare8 0x48 0xf9 5) :=
  ⟨PrepCert.Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b54b : PrepCert.Site 0x20b54b (Form.jcc 4 0x2a) :=
  ⟨PrepCert.Form.jcc_ok _ _,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b552 : PrepCert.Site 0x20b552 (PrepCert.Form.move32X 0x44 0xf6) :=
  ⟨PrepCert.Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b564 : PrepCert.Site 0x20b564 (PrepCert.Form.add32Imm8X 0x41 0xc6 4) :=
  ⟨PrepCert.Form.add32Imm8X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨4,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b568 : PrepCert.Site 0x20b568 (Form.lea 0x49 1 (.sib 12 none 0 (.d8 1))) :=
  ⟨PrepCert.Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b575 : PrepCert.Site 0x20b575 (Form.jcc 4 0xcd) :=
  ⟨PrepCert.Form.jcc_ok _ _,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b5e0 : PrepCert.Site 0x20b5e0 (Form.imm32 0xbb 0x80300014) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b5e5 : PrepCert.Site 0x20b5e5 (Form.xor32 0xc9) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b5e7 : PrepCert.Site 0x20b5e7 (Form.move 0x49 0xce) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b5ea : PrepCert.Site 0x20b5ea (Form.compare8 0x48 0xf9 5) :=
  ⟨PrepCert.Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b5ee : PrepCert.Site 0x20b5ee (Form.jcc 4 0x27) :=
  ⟨PrepCert.Form.jcc_ok _ _,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b5f5 : PrepCert.Site 0x20b5f5 (Form.move32 0xde) :=
  ⟨PrepCert.Form.move32_ok _ rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b606 : PrepCert.Site 0x20b606 (PrepMap.add32Imm8 0xc3 4) :=
  ⟨PrepMap.add32Imm8_prep _ _ rfl rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b609 : PrepCert.Site 0x20b609 (Form.lea 0x49 1 (.base 14 (.d8 1))) :=
  ⟨PrepCert.Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b615 : PrepCert.Site 0x20b615 (Form.jcc 4 0xd0) :=
  ⟨PrepCert.Form.jcc_ok _ _,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

end Kernel.Proofs.Direct.PrepPci
