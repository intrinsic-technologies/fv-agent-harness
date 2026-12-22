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

theorem ip20ab4c : PrepCert.Site 0x20ab4c (PrepCert.Form.load32X 0x44 7 (.base 5 (.d8 0x90))) :=
  ⟨PrepCert.Form.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32X_local _ _ _,by decide +kernel,by decide,
    ⟨4,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ab50 : PrepCert.Site 0x20ab50 (lea32X 0x41 3 (.base 15 (.d32 0x900000))) :=
  ⟨lea32X_prep _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨7,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ab57 : PrepCert.Site 0x20ab57 (PrepCert.Form.load32X 0x44 6 (.base 5 (.d32 0xffffff68))) :=
  ⟨PrepCert.Form.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32X_local _ _ _,by decide +kernel,by decide,
    ⟨7,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ab5e : PrepCert.Site 0x20ab5e (Form.signed32 0x48 0xc0 0xffffffff) :=
  ⟨PrepCert.Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨7,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ab65 : PrepCert.Site 0x20ab65 (cmpReg32X 0x41 0xde) :=
  ⟨cmpReg32X_prep _ _ (by unfold RexNoWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ab68 : PrepCert.Site 0x20ab68 (Form.jcc 3 0x10) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 3 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ab74 : PrepCert.Site 0x20ab74 (PrepCert.Form.jccNear 7 0xffffff5e) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun f => condHolds 7 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ab7a : PrepCert.Site 0x20ab7a (PrepCert.Form.load32 2 (.base 5 (.d32 0xffffff78))) :=
  ⟨PrepCert.Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32_local _ _,by decide +kernel,by decide,
    ⟨6,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ab80 : PrepCert.Site 0x20ab80 (PrepCert.Form.load32 1 (.base 5 (.d32 0xffffff7c))) :=
  ⟨PrepCert.Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32_local _ _,by decide +kernel,by decide,
    ⟨6,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ab86 : PrepCert.Site 0x20ab86 (PrepCert.Form.store64 0x48 2 (.base 5 (.d8 0xc8))) :=
  ⟨PrepCert.Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.store64_local _ _ _,by decide +kernel,by decide,
    ⟨4,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ab8a : PrepCert.Site 0x20ab8a (cmpReg32 0xda) :=
  ⟨cmpReg32_prep _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ab8c : PrepCert.Site 0x20ab8c (Form.jcc 3 0xc) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 3 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ab8e : PrepCert.Site 0x20ab8e (cmpImm32 0xf9 0x900000) :=
  ⟨cmpImm32_prep _ _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ab94 : PrepCert.Site 0x20ab94 (PrepCert.Form.jccNear 7 0xffffff3e) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun f => condHolds 7 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ab9a : PrepCert.Site 0x20ab9a (PrepCert.Form.load32 0 (.base 5 (.d8 0x94))) :=
  ⟨PrepCert.Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32_local _ _,by decide +kernel,by decide,
    ⟨3,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ab9d : PrepCert.Site 0x20ab9d (PrepCert.Form.store64 0x48 0 (.base 5 (.d8 0xa8))) :=
  ⟨PrepCert.Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.store64_local _ _ _,by decide +kernel,by decide,
    ⟨4,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20aba6 : PrepCert.Site 0x20aba6 (PrepCert.Form.store64 0x48 0 (.base 5 (.d8 0xd0))) :=
  ⟨PrepCert.Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.store64_local _ _ _,by decide +kernel,by decide,
    ⟨4,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20abaa : PrepCert.Site 0x20abaa (cmpImm32 0xf9 0xb00001) :=
  ⟨cmpImm32_prep _ _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20abb0 : PrepCert.Site 0x20abb0 (Form.jcc 2 0xd) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20abb2 : PrepCert.Site 0x20abb2 (PrepCert.Form.load64 0x48 0 (.base 5 (.d8 0xc8))) :=
  ⟨PrepCert.Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load64_local _ _ _,by decide +kernel,by decide,
    ⟨4,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20abb9 : PrepCert.Site 0x20abb9 (PrepCert.Form.jccNear 2 0xffffff12) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

end Kernel.Proofs.Direct.PrepMemory
