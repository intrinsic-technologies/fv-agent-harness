import Kernel.Proofs.PortCodecCfgFrame
import Kernel.Proofs.PrepPciForms
import Kernel.Proofs.PortCodecCfgStack

namespace Kernel.Proofs.Direct.PortCodec
open X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot PrepPci
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem ip20b6e4 : PrepCert.Site 0x20b6e4 (shl32 0xe7 8) :=
  ⟨shl32_prep _ _ rfl rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨3,.bits 2,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b6e7 : PrepCert.Site 0x20b6e7 (or32 0xfe) :=
  ⟨or32_prep _ rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b6e9 : PrepCert.Site 0x20b6e9 (orImm32 0xce 0x80000000) :=
  ⟨orImm32_prep _ _ rfl rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨6,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

variable {w : InitialWorld} {l : Loader} {x : View} {j : Nat}

theorem cfgSetup (ip : x.pc = 0x20b6e0) (sp : x.sp = 0x123feb8)
    (di : x.regs[7] = bump (endpoint + j*8)) (si : x.regs[6] = 0) (back : Low x.ram) :
    PrepCert.Cert w l 9 x (CfgSetup j x) := by
  refine cfgPrologue ip sp back ?_
  refine PrepCert.Cert.issue ip20b6e4 rfl trivial (fun _ => ⟨?_,trivial,?_⟩)
  · change inText 0x20b6e7
    unfold inText
    decide
  refine PrepCert.Cert.issue ip20b6e7 rfl trivial (fun _ => ⟨?_,trivial,?_⟩)
  · change inText 0x20b6e9
    unfold inText
    decide
  refine PrepCert.Cert.issue ip20b6e9 rfl trivial (fun _ => ⟨?_,trivial,?_⟩)
  · change inText 0x20b6ef
    unfold inText
    decide
  refine PrepCert.Cert.issue ip20b6ef rfl trivial (fun _ => ⟨?_,trivial,?_⟩)
  · change inText 0x20b6f4
    unfold inText
    decide
  exact cfgCall di si back _

end Kernel.Proofs.Direct.PortCodec
