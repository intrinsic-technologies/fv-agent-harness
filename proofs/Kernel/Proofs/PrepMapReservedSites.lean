import Kernel.Proofs.PrepCert
import Kernel.Proofs.PrepMapLift
import Kernel.Proofs.PrepQuietNear
import Kernel.Proofs.PrepCopyHigh

namespace Kernel.Proofs.Direct.PrepMap
open X86Proofs
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3100000

theorem ip20a8bb : PrepCert.Site 0x20a8bb (Form.cmpImm32 0x49 0xfe 0x3fffffff) :=
  ⟨PrepCert.Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨7,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a8c2 : PrepCert.Site 0x20a8c2 (Form.jcc 7 0xd) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 7 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a8c4 : PrepCert.Site 0x20a8c4 (Form.cmpImm32 0x49 0xfa 0x100000) :=
  ⟨PrepCert.Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨7,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a8cb : PrepCert.Site 0x20a8cb (PrepCert.Form.jccNear 7 0xffffff22) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun f => condHolds 7 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a8d1 : PrepCert.Site 0x20a8d1 (Form.imm64 0x48 0xb9 0x3fffffffff) :=
  ⟨PrepCert.Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨10,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a8db : PrepCert.Site 0x20a8db (Form.cmp64 0x49 0xce) :=
  ⟨PrepCert.Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a8de : PrepCert.Site 0x20a8de (Form.jcc 7 9) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 7 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a8e0 : PrepCert.Site 0x20a8e0 (Form.cmp64 0x4d 0xc2) :=
  ⟨PrepCert.Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a8e3 : PrepCert.Site 0x20a8e3 (PrepCert.Form.jccNear 3 0xffffff0a) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun f => condHolds 3 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a8e9 : PrepCert.Site 0x20a8e9 (Form.cmp64 0x49 0xd6) :=
  ⟨PrepCert.Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a8ec : PrepCert.Site 0x20a8ec (Form.jcc 3 0xd) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 3 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a8f5 : PrepCert.Site 0x20a8f5 (PrepCert.Form.jccNear 2 0xfffffef8) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a8ff : PrepCert.Site 0x20a8ff (Form.jcc 3 0x28) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 3 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a901 : PrepCert.Site 0x20a901 (PrepCert.Form.load32 1 (.base 5 (.d8 0xc8))) :=
  ⟨PrepCert.Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32_local _ _,by decide +kernel,by decide,
    ⟨3,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a904 : PrepCert.Site 0x20a904 (PrepCert.Form.load32 3 (.base 5 (.d8 0xd0))) :=
  ⟨PrepCert.Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32_local _ _,by decide +kernel,by decide,
    ⟨3,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a90e : PrepCert.Site 0x20a90e (PrepCert.Form.jccNear 2 0xfffffedf) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a914 : PrepCert.Site 0x20a914 (Form.jmp8 0x19) :=
  ⟨PrepCert.Form.jmp8_ok _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a916 : PrepCert.Site 0x20a916 (Form.lea 0x49 7 (.base 13 (.d32 0xfffffe))) :=
  ⟨PrepCert.Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨7,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a91d : PrepCert.Site 0x20a91d (Form.cmp64 0x49 0xfe) :=
  ⟨PrepCert.Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a920 : PrepCert.Site 0x20a920 (Form.jcc 7 0xd) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 7 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a922 : PrepCert.Site 0x20a922 (Form.cmp64 0x4d 0xea) :=
  ⟨PrepCert.Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a925 : PrepCert.Site 0x20a925 (Form.jcc 3 0xb) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 3 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a927 : PrepCert.Site 0x20a927 (Form.jmp8 6) :=
  ⟨PrepCert.Form.jmp8_ok _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a929 : PrepCert.Site 0x20a929 (PrepCert.Form.load32 1 (.base 5 (.d8 0xc8))) :=
  ⟨PrepCert.Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32_local _ _,by decide +kernel,by decide,
    ⟨3,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a92c : PrepCert.Site 0x20a92c (PrepCert.Form.load32 3 (.base 5 (.d8 0xd0))) :=
  ⟨PrepCert.Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32_local _ _,by decide +kernel,by decide,
    ⟨3,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a92f : PrepCert.Site 0x20a92f (PrepCert.Form.xor32X 0x45 0xe4) :=
  ⟨PrepCert.Form.xor32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a932 : PrepCert.Site 0x20a932 (PrepCert.Form.store32 1 (.base 5 (.d8 0xc8))) :=
  ⟨PrepCert.Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.store32_local _ _,by decide +kernel,by decide,
    ⟨3,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a935 : PrepCert.Site 0x20a935 (PrepCert.Form.store32 3 (.base 5 (.d8 0xd0))) :=
  ⟨PrepCert.Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.store32_local _ _,by decide +kernel,by decide,
    ⟨3,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a938 : PrepCert.Site 0x20a938 (PrepCert.Form.jmpNear 0xfffffeb6) :=
  ⟨PrepCert.Form.jmpNear_ok _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨5,.pure,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

end Kernel.Proofs.Direct.PrepMap
