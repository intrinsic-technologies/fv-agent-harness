import Kernel.Proofs.IngressRunTimed
import Kernel.Proofs.IngressRunSitesTcp

namespace Kernel.Proofs.Direct.IngressFilter.Timed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open RunIngress
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem ip207737 : Site 0x207737 (PrepMap.cmpReg32X 0x41 0xfb) :=
  Site.make IngressFilter.ip207737 3 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20773a : Site 0x20773a (Form.jcc 3 0x3a) :=
  Site.make IngressFilter.ip20773a 2 (.pure) (fun f => condHolds 3 (StatusFlags.ofRFLAGS f))
    rfl rfl (fun _ _ => rfl)

theorem ip20773c : Site 0x20773c (PrepMap.lea32X 0x41 0 (.base 9 .none)) :=
  Site.make IngressFilter.ip20773c 3 (.pure) (fun _ => false)
    rfl rfl (fun _ _ => rfl)

theorem ip20773f : Site 0x20773f (PrepMap.sub32X 0x44 0xd8) :=
  Site.make IngressFilter.ip20773f 3 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207742 : Site 0x207742 (FsRecovery.Inode.shr32 0xe8 0x1f) :=
  Site.make IngressFilter.ip207742 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207745 : Site 0x207745 (Borrow.sub32Imm8 0xe8 0x1) :=
  Site.make IngressFilter.ip207745 3 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20774d : Site 0x20774d (and32 0xc8) :=
  Site.make IngressFilter.ip20774d 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20774f : Site 0x20774f (PrepPci.shl32 0xe0 0x8) :=
  Site.make IngressFilter.ip20774f 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207752 : Site 0x207752 (PrepMap.add32X 0x41 0xc2) :=
  Site.make IngressFilter.ip207752 3 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207755 : Site 0x207755 (PrepMap.lea32X 0x41 0 (.base 9 (.d8 0xff))) :=
  Site.make IngressFilter.ip207755 4 (.pure) (fun _ => false)
    rfl rfl (fun _ _ => rfl)

theorem ip207759 : Site 0x207759 (PrepMap.sub32X 0x44 0xd8) :=
  Site.make IngressFilter.ip207759 3 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20775c : Site 0x20775c (FsRecovery.Inode.shr32 0xe8 0x1f) :=
  Site.make IngressFilter.ip20775c 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20775f : Site 0x20775f (Borrow.sub32Imm8 0xe8 0x1) :=
  Site.make IngressFilter.ip20775f 3 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207768 : Site 0x207768 (and32 0xc8) :=
  Site.make IngressFilter.ip207768 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20776a : Site 0x20776a (PrepPci.shl32 0xe0 0x0) :=
  Site.make IngressFilter.ip20776a 3 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20776d : Site 0x20776d (PrepMap.add32X 0x41 0xc2) :=
  Site.make IngressFilter.ip20776d 3 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207770 : Site 0x207770 (PrepCert.Form.add32Imm8X 0x41 0xc3 0x2) :=
  Site.make IngressFilter.ip207770 4 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207774 : Site 0x207774 (Form.jmp8 0xc1) :=
  Site.make IngressFilter.ip207774 2 (.pure) (fun _ => true)
    rfl rfl (fun _ _ => rfl)

theorem ip207776 : Site 0x207776 (PrepMap.cmpReg32X 0x41 0xd3) :=
  Site.make IngressFilter.ip207776 3 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207779 : Site 0x207779 (Form.jcc 3 0x19) :=
  Site.make IngressFilter.ip207779 2 (.pure) (fun f => condHolds 3 (StatusFlags.ofRFLAGS f))
    rfl rfl (fun _ _ => rfl)

theorem ip20777b : Site 0x20777b (PrepMap.lea32X 0x41 0 (.base 9 .none)) :=
  Site.make IngressFilter.ip20777b 3 (.pure) (fun _ => false)
    rfl rfl (fun _ _ => rfl)

theorem ip20777e : Site 0x20777e (PrepMap.sub32X 0x44 0xd8) :=
  Site.make IngressFilter.ip20777e 3 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207781 : Site 0x207781 (FsRecovery.Inode.shr32 0xe8 0x1f) :=
  Site.make IngressFilter.ip207781 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207784 : Site 0x207784 (Borrow.sub32Imm8 0xe8 0x1) :=
  Site.make IngressFilter.ip207784 3 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20778c : Site 0x20778c (and32 0xc8) :=
  Site.make IngressFilter.ip20778c 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20778e : Site 0x20778e (PrepPci.shl32 0xe0 0x8) :=
  Site.make IngressFilter.ip20778e 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207791 : Site 0x207791 (PrepMap.add32X 0x41 0xc2) :=
  Site.make IngressFilter.ip207791 3 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207794 : Site 0x207794 (PrepCert.Form.move32X 0x44 0xd0) :=
  Site.make IngressFilter.ip207794 3 (.pure) (fun _ => false)
    rfl rfl (fun _ _ => rfl)

theorem ip207797 : Site 0x207797 (PrepPci.andEax 0xffff) :=
  Site.make IngressFilter.ip207797 5 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20779c : Site 0x20779c (UserAlloc.shr32X 0x41 0xea 0x10) :=
  Site.make IngressFilter.ip20779c 4 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2077a0 : Site 0x2077a0 (PrepMap.add32X 0x41 0xc2) :=
  Site.make IngressFilter.ip2077a0 3 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2077a3 : Site 0x2077a3 (PrepCert.Form.move32X 0x44 0xd0) :=
  Site.make IngressFilter.ip2077a3 3 (.pure) (fun _ => false)
    rfl rfl (fun _ _ => rfl)

theorem ip2077a6 : Site 0x2077a6 (PrepPci.andEax 0xffff) :=
  Site.make IngressFilter.ip2077a6 5 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2077ab : Site 0x2077ab (UserAlloc.shr32X 0x41 0xea 0x10) :=
  Site.make IngressFilter.ip2077ab 4 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2077af : Site 0x2077af (PrepMap.add32X 0x41 0xc2) :=
  Site.make IngressFilter.ip2077af 3 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2077b2 : Site 0x2077b2 (UserCopy.not32X 0x41 0xd2) :=
  Site.make IngressFilter.ip2077b2 3 (.pure) (fun _ => false)
    rfl rfl (fun _ _ => rfl)

theorem ip2077b5 : Site 0x2077b5 (andImm32X 0x41 0xe2 0xffff) :=
  Site.make IngressFilter.ip2077b5 7 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2077bc : Site 0x2077bc (PrepPci.or32X 0x45 0xd0) :=
  Site.make IngressFilter.ip2077bc 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2077bf : Site 0x2077bf (Form.xor32 0xc0) :=
  Site.make IngressFilter.ip2077bf 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2077c1 : Site 0x2077c1 (PrepMap.test32X 0x45 0xc0) :=
  Site.make IngressFilter.ip2077c1 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2077c4 : Site 0x2077c4 (PrepCert.Form.setByte 4 0xc0) :=
  Site.make IngressFilter.ip2077c4 3 (.pure) (fun _ => false)
    rfl rfl (fun _ _ => rfl)

theorem ip2077c7 : Site 0x2077c7 (Form.xor32 0xc9) :=
  Site.make IngressFilter.ip2077c7 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2077c9 : Site 0x2077c9 (PrepCert.Form.xor32X 0x45 0xc0) :=
  Site.make IngressFilter.ip2077c9 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2077cc : Site 0x2077cc (PrepCert.Form.xor32X 0x45 0xc9) :=
  Site.make IngressFilter.ip2077cc 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2077cf : Site 0x2077cf (PrepCert.Form.xor32X 0x45 0xd2) :=
  Site.make IngressFilter.ip2077cf 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2077d2 : Site 0x2077d2 Form.ret :=
  Site.make IngressFilter.ip2077d2 1 (.load) (fun _ => true)
    rfl rfl (fun _ _ => rfl)

end Kernel.Proofs.Direct.IngressFilter.Timed
