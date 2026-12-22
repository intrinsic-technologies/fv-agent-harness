import Kernel.Proofs.IngressRunTimed
import Kernel.Proofs.IngressRunSitesHeader

namespace Kernel.Proofs.Direct.IngressFilter.Timed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open RunIngress
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem ip207570 : Site 0x207570 (PrepCert.Form.xor32X 0x45 0xc0) :=
  Site.make IngressFilter.ip207570 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207578 : Site 0x207578 (Form.xor32 0xc8) :=
  Site.make IngressFilter.ip207578 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20757a : Site 0x20757a (PrepPci.or32X 0x41 0xc0) :=
  Site.make IngressFilter.ip20757a 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207585 : Site 0x207585 (Form.xor32 0xc8) :=
  Site.make IngressFilter.ip207585 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207587 : Site 0x207587 (PrepPci.or32X 0x41 0xc0) :=
  Site.make IngressFilter.ip207587 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20758f : Site 0x20758f (Form.xor32 0xc8) :=
  Site.make IngressFilter.ip20758f 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207591 : Site 0x207591 (PrepPci.or32X 0x41 0xc0) :=
  Site.make IngressFilter.ip207591 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20759c : Site 0x20759c (Form.xor32 0xc8) :=
  Site.make IngressFilter.ip20759c 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20759e : Site 0x20759e (PrepPci.or32X 0x41 0xc0) :=
  Site.make IngressFilter.ip20759e 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2075a5 : Site 0x2075a5 (PrepPci.shl32 0xe0 0x8) :=
  Site.make IngressFilter.ip2075a5 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2075ac : Site 0x2075ac (PrepPci.or32 0xc8) :=
  Site.make IngressFilter.ip2075ac 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2075ae : Site 0x2075ae (xorEax 0x800) :=
  Site.make IngressFilter.ip2075ae 5 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2075b3 : Site 0x2075b3 (PrepPci.or32X 0x41 0xc0) :=
  Site.make IngressFilter.ip2075b3 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2075ba : Site 0x2075ba (xorImm8 0xf0 0x45) :=
  Site.make IngressFilter.ip2075ba 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2075bd : Site 0x2075bd (PrepPci.or32X 0x41 0xc0) :=
  Site.make IngressFilter.ip2075bd 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2075c4 : Site 0x2075c4 (PrepPci.shl32 0xe0 0x8) :=
  Site.make IngressFilter.ip2075c4 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2075cb : Site 0x2075cb (PrepPci.or32 0xc8) :=
  Site.make IngressFilter.ip2075cb 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2075cd : Site 0x2075cd (PrepPci.andEax 0x3fff) :=
  Site.make IngressFilter.ip2075cd 5 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2075d2 : Site 0x2075d2 (PrepPci.or32X 0x41 0xc0) :=
  Site.make IngressFilter.ip2075d2 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2075d9 : Site 0x2075d9 (xorImm8 0xf0 0x6) :=
  Site.make IngressFilter.ip2075d9 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2075dc : Site 0x2075dc (PrepPci.or32X 0x41 0xc0) :=
  Site.make IngressFilter.ip2075dc 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2075e3 : Site 0x2075e3 (PrepPci.shl32 0xe0 0x8) :=
  Site.make IngressFilter.ip2075e3 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2075ea : Site 0x2075ea (PrepPci.or32 0xc8) :=
  Site.make IngressFilter.ip2075ea 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2075ec : Site 0x2075ec (PrepPci.shl32 0xe0 0x8) :=
  Site.make IngressFilter.ip2075ec 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2075f3 : Site 0x2075f3 (PrepPci.or32 0xc8) :=
  Site.make IngressFilter.ip2075f3 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2075f5 : Site 0x2075f5 (PrepPci.shl32 0xe0 0x8) :=
  Site.make IngressFilter.ip2075f5 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2075fc : Site 0x2075fc (PrepPci.or32 0xc8) :=
  Site.make IngressFilter.ip2075fc 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207601 : Site 0x207601 (Form.xor32 0xc8) :=
  Site.make IngressFilter.ip207601 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207603 : Site 0x207603 (PrepPci.or32X 0x41 0xc0) :=
  Site.make IngressFilter.ip207603 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20760a : Site 0x20760a (PrepPci.shl32 0xe0 0x8) :=
  Site.make IngressFilter.ip20760a 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207611 : Site 0x207611 (PrepPci.or32 0xc8) :=
  Site.make IngressFilter.ip207611 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207613 : Site 0x207613 (PrepPci.shl32 0xe0 0x8) :=
  Site.make IngressFilter.ip207613 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20761a : Site 0x20761a (PrepPci.or32 0xc8) :=
  Site.make IngressFilter.ip20761a 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20761c : Site 0x20761c (PrepPci.shl32 0xe0 0x8) :=
  Site.make IngressFilter.ip20761c 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207623 : Site 0x207623 (PrepPci.or32 0xc8) :=
  Site.make IngressFilter.ip207623 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207628 : Site 0x207628 (Form.xor32 0xc8) :=
  Site.make IngressFilter.ip207628 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20762a : Site 0x20762a (PrepPci.or32X 0x41 0xc0) :=
  Site.make IngressFilter.ip20762a 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207631 : Site 0x207631 (PrepPci.shl32 0xe0 0x8) :=
  Site.make IngressFilter.ip207631 3 (.bits 2) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207638 : Site 0x207638 (PrepPci.or32 0xc8) :=
  Site.make IngressFilter.ip207638 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20763e : Site 0x20763e (Form.xor32 0xc8) :=
  Site.make IngressFilter.ip20763e 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip207640 : Site 0x207640 (PrepPci.or32X 0x41 0xc0) :=
  Site.make IngressFilter.ip207640 3 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

end Kernel.Proofs.Direct.IngressFilter.Timed
