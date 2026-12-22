import Kernel.Proofs.PrepRamClear
import Kernel.Proofs.PrepCertRegisters

namespace Kernel.Proofs.Direct.PrepRam.StackSetup
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem ip20035f : PrepCert.Site 0x20035f (Form.move 0x48 0xc2) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.move_local _ _,by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip200362 : PrepCert.Site 0x200362 (Form.xor32 0xc0) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,PrepCert.Form.xor32_local _,by decide +kernel,by decide,
    ⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip200364 : PrepCert.Site 0x200364 (Form.imm32 0xbf 0x1220000) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),PrepCert.Form.imm32_local _ _,by decide +kernel,
    by decide,⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip200369 : PrepCert.Site 0x200369 (Form.imm32 0xb9 0x4000) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),PrepCert.Form.imm32_local _ _,by decide +kernel,
    by decide,⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

def start (x : View) : View :=
  { x with pc := 0x20035f, ram := memStore x.ram 0x20d20c (0x800000#32) }

theorem registers {w : InitialWorld} {l : Loader} {x : View} (sp : x.regs[4] = 0x1240000) :
    PrepCert.Cert w l 4 (start x) (StackPost x.ram x.regs[0]) := by
  refine PrepCert.Cert.issue ip20035f rfl trivial fun a => ⟨?_,trivial,?_⟩
  · change inText 0x200362
    unfold inText; decide
  refine PrepCert.Cert.issue ip200362 rfl trivial fun b => ⟨?_,trivial,?_⟩
  · change inText 0x200364
    unfold inText; decide
  refine PrepCert.Cert.issue ip200364 rfl trivial fun c => ⟨?_,trivial,?_⟩
  · change inText 0x200369
    unfold inText; decide
  refine PrepCert.Cert.issue ip200369 rfl trivial fun d => ⟨?_,trivial,.done ?_⟩
  · change inText 0x20036e
    unfold inText; decide
  refine ⟨rfl,?_,?_,?_,?_,?_,rfl⟩
  all_goals direct_regs [Form.move,Form.xor32,Form.imm32,shortReg,start,sp]

end Kernel.Proofs.Direct.PrepRam.StackSetup
