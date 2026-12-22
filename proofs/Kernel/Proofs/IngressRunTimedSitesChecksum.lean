import Kernel.Proofs.IngressRunTimed
import Kernel.Proofs.IngressRunSitesChecksum

namespace Kernel.Proofs.Direct.IngressFilter.Timed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open RunIngress
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem ip207699 : Site 0x207699 (PrepCert.Form.xor32X 0x45 0xd2) :=
  Site.make IngressFilter.ip207699 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20769c : Site 0x20769c (Form.imm32 0xb9 0xe) :=
  Site.make IngressFilter.ip20769c 5 (.pure) (fun _ => false)
    rfl rfl (fun _ _ => rfl)

theorem ip2076a5 : Site 0x2076a5 (PrepPci.shl32 0xe0 0x8) :=
  Site.make IngressFilter.ip2076a5 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2076a8 : Site 0x2076a8 (PrepMap.add32X 0x41 0xc2) :=
  Site.make IngressFilter.ip2076a8 3 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2076b0 : Site 0x2076b0 (PrepMap.add32X 0x41 0xc2) :=
  Site.make IngressFilter.ip2076b0 3 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2076b3 : Site 0x2076b3 (PrepMap.add32Imm8 0xc1 0x2) :=
  Site.make IngressFilter.ip2076b3 3 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2076b6 : Site 0x2076b6 (Form.cmp32 0xf9 0x22) :=
  Site.make IngressFilter.ip2076b6 3 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2076b9 : Site 0x2076b9 (Form.jcc 2 0xe6) :=
  Site.make IngressFilter.ip2076b9 2 (.pure) (fun f => condHolds 2 (StatusFlags.ofRFLAGS f))
    rfl rfl (fun _ _ => rfl)

theorem ip2076bb : Site 0x2076bb (PrepCert.Form.move32X 0x44 0xd0) :=
  Site.make IngressFilter.ip2076bb 3 (.pure) (fun _ => false)
    rfl rfl (fun _ _ => rfl)

theorem ip2076be : Site 0x2076be (PrepPci.andEax 0xffff) :=
  Site.make IngressFilter.ip2076be 5 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2076c3 : Site 0x2076c3 (UserAlloc.shr32X 0x41 0xea 0x10) :=
  Site.make IngressFilter.ip2076c3 4 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2076c7 : Site 0x2076c7 (PrepMap.add32X 0x41 0xc2) :=
  Site.make IngressFilter.ip2076c7 3 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2076ca : Site 0x2076ca (PrepCert.Form.move32X 0x44 0xd0) :=
  Site.make IngressFilter.ip2076ca 3 (.pure) (fun _ => false)
    rfl rfl (fun _ _ => rfl)

theorem ip2076cd : Site 0x2076cd (PrepPci.andEax 0xffff) :=
  Site.make IngressFilter.ip2076cd 5 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2076d2 : Site 0x2076d2 (UserAlloc.shr32X 0x41 0xea 0x10) :=
  Site.make IngressFilter.ip2076d2 4 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2076d6 : Site 0x2076d6 (PrepMap.add32X 0x41 0xc2) :=
  Site.make IngressFilter.ip2076d6 3 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2076d9 : Site 0x2076d9 (UserCopy.not32X 0x41 0xd2) :=
  Site.make IngressFilter.ip2076d9 3 (.pure) (fun _ => false)
    rfl rfl (fun _ _ => rfl)

theorem ip2076dc : Site 0x2076dc (andImm32X 0x41 0xe2 0xffff) :=
  Site.make IngressFilter.ip2076dc 7 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2076e3 : Site 0x2076e3 (PrepPci.or32X 0x45 0xd0) :=
  Site.make IngressFilter.ip2076e3 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2076e6 : Site 0x2076e6 (PrepMap.lea32X 0x45 2 (.base 11 (.d8 0x6))) :=
  Site.make IngressFilter.ip2076e6 4 (.pure) (fun _ => false)
    rfl rfl (fun _ _ => rfl)

theorem ip2076ee : Site 0x2076ee (PrepPci.shl32 0xe0 0x8) :=
  Site.make IngressFilter.ip2076ee 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2076f5 : Site 0x2076f5 (PrepPci.or32 0xc8) :=
  Site.make IngressFilter.ip2076f5 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2076f7 : Site 0x2076f7 (PrepMap.add32X 0x41 0xc2) :=
  Site.make IngressFilter.ip2076f7 3 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2076fe : Site 0x2076fe (PrepPci.shl32 0xe0 0x8) :=
  Site.make IngressFilter.ip2076fe 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207705 : Site 0x207705 (PrepPci.or32 0xc8) :=
  Site.make IngressFilter.ip207705 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207707 : Site 0x207707 (PrepMap.add32X 0x41 0xc2) :=
  Site.make IngressFilter.ip207707 3 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20770e : Site 0x20770e (PrepPci.shl32 0xe0 0x8) :=
  Site.make IngressFilter.ip20770e 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207715 : Site 0x207715 (PrepPci.or32 0xc8) :=
  Site.make IngressFilter.ip207715 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207717 : Site 0x207717 (PrepMap.add32X 0x41 0xc2) :=
  Site.make IngressFilter.ip207717 3 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20771e : Site 0x20771e (PrepPci.shl32 0xe0 0x8) :=
  Site.make IngressFilter.ip20771e 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207725 : Site 0x207725 (PrepPci.or32 0xc8) :=
  Site.make IngressFilter.ip207725 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207727 : Site 0x207727 (PrepMap.add32X 0x41 0xc2) :=
  Site.make IngressFilter.ip207727 3 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20772a : Site 0x20772a (PrepMap.lea32X 0x45 1 (.base 11 (.d8 0x21))) :=
  Site.make IngressFilter.ip20772a 4 (.pure) (fun _ => false)
    rfl rfl (fun _ _ => rfl)

theorem ip20772e : Site 0x20772e (Form.imm32X 0x41 0xbb 0x22) :=
  Site.make IngressFilter.ip20772e 6 (.pure) (fun _ => false)
    rfl rfl (fun _ _ => rfl)

theorem ip207734 : Site 0x207734 (PrepMap.lea32 7 (.base 2 (.d8 0xff))) :=
  Site.make IngressFilter.ip207734 3 (.pure) (fun _ => false)
    rfl rfl (fun _ _ => rfl)

end Kernel.Proofs.Direct.IngressFilter.Timed
