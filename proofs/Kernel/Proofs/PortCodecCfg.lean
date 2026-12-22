import Kernel.Proofs.PortCodecCfgSetup
import Kernel.Proofs.PrepQuietNear

namespace Kernel.Proofs.Direct.PortCodec
open X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot PrepPci
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem ip20b6ff : PrepCert.Site 0x20b6ff (PrepCert.Form.jmpNear 0xffffbde4) :=
  ⟨PrepCert.Form.jmpNear_ok _,PrepCert.Form.jmpNear_local _,
    by decide +kernel,by decide,⟨5,.pure,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

variable {w : InitialWorld} {l : Loader} {x : View}

theorem cfgReturn (ip : x.pc = 0x2074da) (sp : x.sp = 0x123fea8)
    (back : Low x.ram) (ret : memLoad x.ram 0x123fea8 64 = 0x20b6f9) :
    PrepCert.Cert w l 5 x (CfgReturn x) := by
  refine cfgRestore ip sp back ret ?_
  prep_jmp_near ip20b6ff to 0x2074e8
  refine PrepCert.Cert.issue ip2074e8 rfl trivial (fun _ => ⟨?_,trivial,.done (return_result x)⟩)
  change inText 0x2074ea
  unfold inText
  decide

end Kernel.Proofs.Direct.PortCodec
