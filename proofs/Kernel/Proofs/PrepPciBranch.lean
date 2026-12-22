import Kernel.Proofs.PrepPciTestOps
import Kernel.Proofs.PrepQuietNear

namespace Kernel.Proofs.Direct.PrepPci.Check

open X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {c : Check} {pc fall : Addr} {x : View} {value : BitVec 32}
variable {w : InitialWorld} {l : Loader}

theorem Code.branchSite (code : c.Code pc fall) :
    PrepCert.Site (c.jcc pc) (PrepCert.Form.jccNear c.cc (c.disp pc)) :=
  ⟨PrepCert.Form.jccNear_ok _ _,PrepCert.Form.jccNear_local _ _,
    code.2.2.1.1,code.2.2.1.2,
    ⟨6,.pure,fun f => condHolds c.cc (StatusFlags.ofRFLAGS f),rfl⟩,
    by prep_upper,by prep_df⟩

structure Result (c : Check) (fall : Addr) (value : BitVec 32) (x y : View) : Prop where
  ram : y.ram = x.ram
  keep : KeepsRegs [0] x.regs y.regs
  out : (y.pc = fall ∧ c.accept value) ∨ (y.pc = 0x20b6cd ∧ ¬ c.accept value)

theorem branch (code : c.Code pc fall) (ip : x.pc = pc) (eax : x.regs[0] = value.setWidth 64) :
    PrepCert.Cert w l (c.cost+1) x (c.Result fall value x) := by
  refine (certify code ip eax).bind fun y ok => ?_
  refine PrepCert.Cert.jccNear code.branchSite 0x20b6cd fall code.2.2.2.1 code.2.2.2.2.1
    (by unfold inText; decide) code.2.2.2.2.2 ok.ip (PrepCert.Cert.done ?_)
  refine ⟨ok.ram,ok.keep,?_⟩
  cases take : condHolds c.cc (StatusFlags.ofRFLAGS y.flags) with
  | false => exact .inl ⟨rfl,ok.pass.mp take⟩
  | true => exact .inr ⟨rfl,fun h => Bool.noConfusion (take.symm.trans (ok.pass.mpr h))⟩

end Kernel.Proofs.Direct.PrepPci.Check
