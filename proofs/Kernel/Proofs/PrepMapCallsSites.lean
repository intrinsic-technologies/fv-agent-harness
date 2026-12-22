import Kernel.Proofs.PrepCert
import Kernel.Proofs.PrepMapLift
import Kernel.Proofs.PrepQuietNear
import Kernel.Proofs.PrepMapBytes
import Kernel.Proofs.PrepParamsByteLift
import Kernel.Proofs.PrepCopyHigh
import Kernel.Proofs.PrepPciForms

namespace Kernel.Proofs.Direct.PrepMap
open X86Proofs
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3100000

theorem ip20a6ce : PrepCert.Site 0x20a6ce (PrepCert.Form.load32X 0x45 4 (.base 15 (.d8 0x14))) :=
  ⟨PrepCert.Form.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32X_local _ _ _,by decide +kernel,by decide,
    ⟨4,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a6d2 : PrepCert.Site 0x20a6d2 (lea32X 0x41 1 (.sib 12 none 0 (.d8 0xfc))) :=
  ⟨lea32X_prep _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a6d7 : PrepCert.Site 0x20a6d7 (Form.cmp32 0xf9 0) :=
  ⟨PrepCert.Form.cmp32_ok _ _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a6da : PrepCert.Site 0x20a6da (PrepCert.Form.jccNear 5 0x3f8) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a6e0 : PrepCert.Site 0x20a6e0 (PrepCert.Form.load32X 0x41 7 (.base 15 (.d8 0x18))) :=
  ⟨PrepCert.Form.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32X_local _ _ _,by decide +kernel,by decide,
    ⟨4,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a6e4 : PrepCert.Site 0x20a6e4 (PrepCert.Form.testByteX 0x40 0xc7 3) :=
  ⟨PrepParams.RegStep.prep (PrepCert.Form.testByteX_raw _ _ _ (by unfold RexPrefix; decide) rfl rfl),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨4,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a6e8 : PrepCert.Site 0x20a6e8 (PrepCert.Form.jccNear 5 0x3ea) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a6ee : PrepCert.Site 0x20a6ee (Form.move 0x49 0xf6) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a6f1 : PrepCert.Site 0x20a6f1 (PrepCert.Form.move32X 0x44 0xe6) :=
  ⟨PrepCert.Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a6f4 : PrepCert.Site 0x20a6f4 (PrepPci.shl32 0xe6 4) :=
  ⟨PrepPci.shl32_prep _ _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 2,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a6f7 : PrepCert.Site 0x20a6f7 (Form.lea 0x48 2 (.base 5 (.d32 0xffffff50))) :=
  ⟨PrepCert.Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨7,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a6fe : PrepCert.Site 0x20a6fe (PrepCert.Form.call 0x76d) :=
  ⟨PrepCert.Form.call_ok _,
    PrepCert.Form.call_local _,by decide +kernel,by decide,
    ⟨5,.push,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a703 : PrepCert.Site 0x20a703 (test32 0xc0) :=
  ⟨test32_prep _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a705 : PrepCert.Site 0x20a705 (PrepCert.Form.jccNear 4 0x3c6) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a70b : PrepCert.Site 0x20a70b (PrepCert.Form.load32X 0x41 3 (.base 15 (.d8 0x10))) :=
  ⟨PrepCert.Form.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32X_local _ _ _,by decide +kernel,by decide,
    ⟨4,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a70f : PrepCert.Site 0x20a70f (Form.lea 0x48 2 (.base 5 (.d32 0xffffff58))) :=
  ⟨PrepCert.Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨7,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a716 : PrepCert.Site 0x20a716 (Form.move32 0xdf) :=
  ⟨PrepCert.Form.move32_ok _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a718 : PrepCert.Site 0x20a718 (Form.imm32 0xbe 0x100) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a71d : PrepCert.Site 0x20a71d (PrepCert.Form.call 0x74e) :=
  ⟨PrepCert.Form.call_ok _,
    PrepCert.Form.call_local _,by decide +kernel,by decide,
    ⟨5,.push,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a722 : PrepCert.Site 0x20a722 (test32 0xc0) :=
  ⟨test32_prep _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a724 : PrepCert.Site 0x20a724 (PrepCert.Form.jccNear 4 0x3a7) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a72a : PrepCert.Site 0x20a72a (Form.xor32 0xc9) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a72c : PrepCert.Site 0x20a72c (Form.signed32 0x48 0xc0 0xffffffff) :=
  ⟨PrepCert.Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨7,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a733 : PrepCert.Site 0x20a733 (Form.jmp8 0xd) :=
  ⟨PrepCert.Form.jmp8_ok _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a735 : PrepCert.Site 0x20a735 (Form.inc64 0x48 0xc1) :=
  ⟨PrepCert.Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a738 : PrepCert.Site 0x20a738 (Form.compare8 0x48 0xf9 2) :=
  ⟨PrepCert.Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a73c : PrepCert.Site 0x20a73c (PrepCert.Form.jccNear 4 0x1fb) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a74d : PrepCert.Site 0x20a74d (Form.jcc 7 0xe6) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 7 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a74f : PrepCert.Site 0x20a74f (PrepCert.Form.load32 2 (.sib 5 (some 1) 3 (.d32 0xffffff54))) :=
  ⟨PrepCert.Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load32_local _ _,by decide +kernel,by decide,
    ⟨7,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a756 : PrepCert.Site 0x20a756 (Form.cmp64 0x49 0xd6) :=
  ⟨PrepCert.Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a759 : PrepCert.Site 0x20a759 (Form.jcc 3 0xda) :=
  ⟨PrepCert.Form.jcc_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 3 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

end Kernel.Proofs.Direct.PrepMap
