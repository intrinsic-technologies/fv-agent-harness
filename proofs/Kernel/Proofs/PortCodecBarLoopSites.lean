import Kernel.Proofs.PrepMapLift
import Kernel.Proofs.PrepCert
import Kernel.Proofs.PrepPciImage

namespace Kernel.Proofs.Direct.PortCodec
open X86Proofs
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

theorem ip20b4ea : PrepCert.Site 0x20b4ea (PrepCert.Form.load32X 0x41 3 (.base 14 (.d32 0x20c520))) :=
  ⟨PrepCert.Form.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide)
      (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32X_local _ _ _,
    by decide +kernel,by decide,⟨7,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b4f1 : PrepCert.Site 0x20b4f1 (PrepMap.lea32X 0x41 6 (.base 14 (.d32 0x80300010))) :=
  ⟨PrepMap.lea32X_prep _ _ _ (by unfold RexNoWPrefix; decide)
      (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨7,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b4f8 : PrepCert.Site 0x20b4f8 (Form.imm32 0xbf 0xcf8) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.imm32_local _ _,
    by decide +kernel,by decide,⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b502 : PrepCert.Site 0x20b502 (Form.imm32 0xbf 0xcfc) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.imm32_local _ _,
    by decide +kernel,by decide,⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b507 : PrepCert.Site 0x20b507 (Form.move32 0xde) :=
  ⟨PrepCert.Form.move32_ok _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b50e : PrepCert.Site 0x20b50e (Form.add8 0x49 0xc6 4) :=
  ⟨PrepCert.Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.add8_local _ _ _,
    by decide +kernel,by decide,⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b512 : PrepCert.Site 0x20b512 (Form.compare8 0x49 0xfe 0x18) :=
  ⟨PrepCert.Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.compare8_local _ _ _,
    by decide +kernel,by decide,⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b516 : PrepCert.Site 0x20b516 (Form.jcc 5 0xd2) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.jcc_local _ _,
    by decide +kernel,by decide,⟨2,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b58e : PrepCert.Site 0x20b58e (PrepCert.Form.load32X 0x41 3 (.base 14 (.d32 0x20c560))) :=
  ⟨PrepCert.Form.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide)
      (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32X_local _ _ _,
    by decide +kernel,by decide,⟨7,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b595 : PrepCert.Site 0x20b595 (PrepMap.lea32X 0x41 6 (.base 14 (.d32 0x80300010))) :=
  ⟨PrepMap.lea32X_prep _ _ _ (by unfold RexNoWPrefix; decide)
      (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨7,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b59c : PrepCert.Site 0x20b59c (Form.imm32 0xbf 0xcf8) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.imm32_local _ _,
    by decide +kernel,by decide,⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b5a6 : PrepCert.Site 0x20b5a6 (Form.imm32 0xbf 0xcfc) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.imm32_local _ _,
    by decide +kernel,by decide,⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b5ab : PrepCert.Site 0x20b5ab (Form.move32 0xde) :=
  ⟨PrepCert.Form.move32_ok _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b5b2 : PrepCert.Site 0x20b5b2 (Form.add8 0x49 0xc6 4) :=
  ⟨PrepCert.Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.add8_local _ _ _,
    by decide +kernel,by decide,⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b5b6 : PrepCert.Site 0x20b5b6 (Form.compare8 0x49 0xfe 0x18) :=
  ⟨PrepCert.Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.compare8_local _ _ _,
    by decide +kernel,by decide,⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b5ba : PrepCert.Site 0x20b5ba (Form.jcc 5 0xd2) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.jcc_local _ _,
    by decide +kernel,by decide,⟨2,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

end Kernel.Proofs.Direct.PortCodec
