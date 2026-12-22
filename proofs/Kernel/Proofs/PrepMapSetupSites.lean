import Kernel.Proofs.PrepCert
import Kernel.Proofs.PrepMapLift
import Kernel.Proofs.PrepQuietNear
import Kernel.Proofs.PrepMapBytes
import Kernel.Proofs.PrepParamsByteLift
import Kernel.Proofs.PrepMemoryForms

namespace Kernel.Proofs.Direct.PrepMap
open X86Proofs
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3100000

theorem ip20a5c3 : PrepCert.Site 0x20a5c3 (PrepCert.Form.load64 0x4c 1 (.base 5 (.d32 0xffffff40))) :=
  ⟨PrepCert.Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load64_local _ _ _,by decide +kernel,by decide,
    ⟨7,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a5ca : PrepCert.Site 0x20a5ca (PrepCert.Form.load64 0x4c 2 (.base 5 (.d32 0xffffff48))) :=
  ⟨PrepCert.Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.load64_local _ _ _,by decide +kernel,by decide,
    ⟨7,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a5d1 : PrepCert.Site 0x20a5d1 (Form.move 0x4c 0xd2) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a5d4 : PrepCert.Site 0x20a5d4 (Form.shr64 0x48 0xea 0x20) :=
  ⟨PrepCert.Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨4,.bits 2,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a5d8 : PrepCert.Site 0x20a5d8 (Form.move 0x4d 0xc8) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a5db : PrepCert.Site 0x20a5db (Form.shr64 0x49 0xe8 0x20) :=
  ⟨PrepCert.Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨4,.bits 2,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a5df : PrepCert.Site 0x20a5df (Form.xor32 0xff) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a5e1 : PrepCert.Site 0x20a5e1 (Form.move32 0xd1) :=
  ⟨PrepCert.Form.move32_ok _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a5e3 : PrepCert.Site 0x20a5e3 (sub32X 0x44 0xd1) :=
  ⟨sub32X_prep _ _ (by unfold RexNoWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a5e6 : PrepCert.Site 0x20a5e6 (PrepCert.Form.jccNear 6 0xac) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun f => condHolds 6 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a5ec : PrepCert.Site 0x20a5ec (PrepCert.Form.store64 0x4c 0 (.base 5 (.d8 0xb0))) :=
  ⟨PrepCert.Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.store64_local _ _ _,by decide +kernel,by decide,
    ⟨4,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a5f0 : PrepCert.Site 0x20a5f0 (Form.cmp32 0xf9 0x18) :=
  ⟨PrepCert.Form.cmp32_ok _ _ rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a5f3 : PrepCert.Site 0x20a5f3 (PrepCert.Form.store64 0x4c 1 (.base 5 (.d8 0xa8))) :=
  ⟨PrepCert.Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.store64_local _ _ _,by decide +kernel,by decide,
    ⟨4,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a5f7 : PrepCert.Site 0x20a5f7 (PrepCert.Form.store64 0x4c 2 (.base 5 (.d8 0xb8))) :=
  ⟨PrepCert.Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.store64_local _ _ _,by decide +kernel,by decide,
    ⟨4,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a5fb : PrepCert.Site 0x20a5fb (PrepCert.Form.jccNear 3 0x15f) :=
  ⟨PrepCert.Form.jccNear_ok _ _,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨6,.pure,fun f => condHolds 3 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a760 : PrepCert.Site 0x20a760 (PrepCert.Form.move32X 0x44 0xd6) :=
  ⟨PrepCert.Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a763 : PrepCert.Site 0x20a763 (PrepCert.Form.store64 0x48 6 (.base 5 (.d32 0xffffff30))) :=
  ⟨PrepCert.Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.store64_local _ _ _,by decide +kernel,by decide,
    ⟨7,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a76a : PrepCert.Site 0x20a76a (PrepCert.Form.move32X 0x44 0xce) :=
  ⟨PrepCert.Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a76d : PrepCert.Site 0x20a76d (PrepCert.Form.store64 0x48 6 (.base 5 (.d32 0xffffff38))) :=
  ⟨PrepCert.Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.store64_local _ _ _,by decide +kernel,by decide,
    ⟨7,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a774 : PrepCert.Site 0x20a774 (PrepCert.Form.immByteX 0x41 0xb1 1) :=
  ⟨PrepParams.RegStep.prep (PrepCert.Form.immByteX_raw _ _ _ (by unfold RexPrefix; decide) (by decide)),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a777 : PrepCert.Site 0x20a777 (Form.xor32 0xdb) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a779 : PrepCert.Site 0x20a779 (Form.imm64 0x49 0xb8 0x100000001) :=
  ⟨PrepCert.Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨10,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a783 : PrepCert.Site 0x20a783 (Form.imm64 0x49 0xbd 0x22fffd000001) :=
  ⟨PrepCert.Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨10,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a78d : PrepCert.Site 0x20a78d (PrepCert.Form.move32X 0x44 0xd6) :=
  ⟨PrepCert.Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a790 : PrepCert.Site 0x20a790 (PrepCert.Form.storeImm32Legacy (.base 5 (.d8 0xc8)) 0) :=
  ⟨PrepCert.Form.storeImm32Legacy_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.storeImm32Legacy_local _ _,by decide +kernel,by decide,
    ⟨7,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a797 : PrepCert.Site 0x20a797 (PrepCert.Form.storeImm32Legacy (.base 5 (.d8 0xd0)) 0) :=
  ⟨PrepCert.Form.storeImm32Legacy_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.storeImm32Legacy_local _ _,by decide +kernel,by decide,
    ⟨7,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a79e : PrepCert.Site 0x20a79e (Form.xor32 0xff) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a7a0 : PrepCert.Site 0x20a7a0 (PrepCert.Form.store64 0x48 7 (.base 5 (.d8 0xc0))) :=
  ⟨PrepCert.Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.store64_local _ _ _,by decide +kernel,by decide,
    ⟨4,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20a7a4 : PrepCert.Site 0x20a7a4 (Form.nop [0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨PrepCert.Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨12,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

end Kernel.Proofs.Direct.PrepMap
