import Kernel.Proofs.IngressRunTimed
import Kernel.Proofs.IngressRunSitesLength

namespace Kernel.Proofs.Direct.IngressFilter.Timed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open RunIngress
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem ip207647 : Site 0x207647 (PrepPci.shl32 0xe0 0x8) :=
  Site.make IngressFilter.ip207647 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20764e : Site 0x20764e (PrepPci.or32 0xc8) :=
  Site.make IngressFilter.ip20764e 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207650 : Site 0x207650 (PrepCert.Form.move32X 0x41 0xc1) :=
  Site.make IngressFilter.ip207650 3 (.pure) (fun _ => false)
    rfl rfl (fun _ _ => rfl)

theorem ip207653 : Site 0x207653 (PrepMap.lea32X 0x41 0 (.base 9 (.d8 0xd8))) :=
  Site.make IngressFilter.ip207653 4 (.pure) (fun _ => false)
    rfl rfl (fun _ _ => rfl)

theorem ip207657 : Site 0x207657 (FsRecovery.Inode.shr32 0xe8 0x1f) :=
  Site.make IngressFilter.ip207657 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20765a : Site 0x20765a (PrepPci.or32X 0x41 0xc0) :=
  Site.make IngressFilter.ip20765a 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20765d : Site 0x20765d (PrepMap.lea32X 0x41 1 (.base 9 (.d8 0xe))) :=
  Site.make IngressFilter.ip20765d 4 (.pure) (fun _ => false)
    rfl rfl (fun _ _ => rfl)

theorem ip207661 : Site 0x207661 (Form.move32 0xd0) :=
  Site.make IngressFilter.ip207661 2 (.pure) (fun _ => false)
    rfl rfl (fun _ _ => rfl)

theorem ip207663 : Site 0x207663 (PrepMap.sub32 0xc8) :=
  Site.make IngressFilter.ip207663 2 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207665 : Site 0x207665 (FsRecovery.Inode.shr32 0xe8 0x1f) :=
  Site.make IngressFilter.ip207665 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207668 : Site 0x207668 (PrepPci.or32X 0x41 0xc0) :=
  Site.make IngressFilter.ip207668 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20766b : Site 0x20766b (PrepMap.lea32X 0x45 3 (.base 9 (.d8 0xec))) :=
  Site.make IngressFilter.ip20766b 4 (.pure) (fun _ => false)
    rfl rfl (fun _ _ => rfl)

theorem ip20766f : Site 0x20766f (PrepCert.Form.move32X 0x44 0xd8) :=
  Site.make IngressFilter.ip20766f 3 (.pure) (fun _ => false)
    rfl rfl (fun _ _ => rfl)

theorem ip207672 : Site 0x207672 (FsRecovery.Inode.shr32 0xe8 0x1f) :=
  Site.make IngressFilter.ip207672 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207675 : Site 0x207675 (Borrow.sub32Imm8 0xe8 0x1) :=
  Site.make IngressFilter.ip207675 3 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207678 : Site 0x207678 (Borrow.and32X 0x41 0xc3) :=
  Site.make IngressFilter.ip207678 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20767f : Site 0x20767f (FsRecovery.Inode.shr32 0xe8 0x4) :=
  Site.make IngressFilter.ip20767f 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207682 : Site 0x207682 (PrepMap.lea32 1 (.base 0 (.d8 0xfb))) :=
  Site.make IngressFilter.ip207682 3 (.pure) (fun _ => false)
    rfl rfl (fun _ _ => rfl)

theorem ip207685 : Site 0x207685 (FsRecovery.Inode.shr32 0xe9 0x1f) :=
  Site.make IngressFilter.ip207685 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207688 : Site 0x207688 (PrepPci.or32X 0x41 0xc8) :=
  Site.make IngressFilter.ip207688 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20768b : Site 0x20768b (PrepPci.shl32 0xe0 0x2) :=
  Site.make IngressFilter.ip20768b 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20768e : Site 0x20768e (PrepCert.Form.move32X 0x44 0xd9) :=
  Site.make IngressFilter.ip20768e 3 (.pure) (fun _ => false)
    rfl rfl (fun _ _ => rfl)

theorem ip207691 : Site 0x207691 (PrepMap.sub32 0xc1) :=
  Site.make IngressFilter.ip207691 2 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207693 : Site 0x207693 (FsRecovery.Inode.shr32 0xe9 0x1f) :=
  Site.make IngressFilter.ip207693 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207696 : Site 0x207696 (PrepPci.or32X 0x41 0xc8) :=
  Site.make IngressFilter.ip207696 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

end Kernel.Proofs.Direct.IngressFilter.Timed
