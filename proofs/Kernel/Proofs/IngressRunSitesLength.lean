import Kernel.Proofs.IngressRunSlotRegs
import Kernel.Proofs.FsRecoverySlotInodeForms
import Kernel.Proofs.IngressRunLogic
import Kernel.Proofs.LoaderBoundaryPid
import Kernel.Proofs.UserCopyRunSlotLeaf

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace IngressFilter

theorem ip207647 : SlotModel.Site 0x207647 (PrepPci.shl32 0xe0 0x8) :=
  ⟨SlotModel.PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20764e : SlotModel.Site 0x20764e (PrepPci.or32 0xc8) :=
  ⟨SlotModel.PrepPci.or32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207650 : SlotModel.Site 0x207650 (PrepCert.Form.move32X 0x41 0xc1) :=
  ⟨SlotModel.PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207653 : SlotModel.Site 0x207653 (PrepMap.lea32X 0x41 0 (.base 9 (.d8 0xd8))) :=
  ⟨SlotModel.PrepMap.lea32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207657 : SlotModel.Site 0x207657 (FsRecovery.Inode.shr32 0xe8 0x1f) :=
  ⟨SlotModel.FsRecovery.Inode.shr32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20765a : SlotModel.Site 0x20765a (PrepPci.or32X 0x41 0xc0) :=
  ⟨SlotModel.PrepPci.or32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20765d : SlotModel.Site 0x20765d (PrepMap.lea32X 0x41 1 (.base 9 (.d8 0xe))) :=
  ⟨SlotModel.PrepMap.lea32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207661 : SlotModel.Site 0x207661 (Form.move32 0xd0) :=
  ⟨SlotModel.Form.move32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207663 : SlotModel.Site 0x207663 (PrepMap.sub32 0xc8) :=
  ⟨SlotModel.PrepMap.sub32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207665 : SlotModel.Site 0x207665 (FsRecovery.Inode.shr32 0xe8 0x1f) :=
  ⟨SlotModel.FsRecovery.Inode.shr32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207668 : SlotModel.Site 0x207668 (PrepPci.or32X 0x41 0xc0) :=
  ⟨SlotModel.PrepPci.or32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20766b : SlotModel.Site 0x20766b (PrepMap.lea32X 0x45 3 (.base 9 (.d8 0xec))) :=
  ⟨SlotModel.PrepMap.lea32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20766f : SlotModel.Site 0x20766f (PrepCert.Form.move32X 0x44 0xd8) :=
  ⟨SlotModel.PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207672 : SlotModel.Site 0x207672 (FsRecovery.Inode.shr32 0xe8 0x1f) :=
  ⟨SlotModel.FsRecovery.Inode.shr32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207675 : SlotModel.Site 0x207675 (Borrow.sub32Imm8 0xe8 0x1) :=
  ⟨SlotModel.Borrow.sub32Imm8_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207678 : SlotModel.Site 0x207678 (Borrow.and32X 0x41 0xc3) :=
  ⟨SlotModel.Borrow.and32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20767f : SlotModel.Site 0x20767f (FsRecovery.Inode.shr32 0xe8 0x4) :=
  ⟨SlotModel.FsRecovery.Inode.shr32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207682 : SlotModel.Site 0x207682 (PrepMap.lea32 1 (.base 0 (.d8 0xfb))) :=
  ⟨SlotModel.PrepMap.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207685 : SlotModel.Site 0x207685 (FsRecovery.Inode.shr32 0xe9 0x1f) :=
  ⟨SlotModel.FsRecovery.Inode.shr32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207688 : SlotModel.Site 0x207688 (PrepPci.or32X 0x41 0xc8) :=
  ⟨SlotModel.PrepPci.or32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20768b : SlotModel.Site 0x20768b (PrepPci.shl32 0xe0 0x2) :=
  ⟨SlotModel.PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20768e : SlotModel.Site 0x20768e (PrepCert.Form.move32X 0x44 0xd9) :=
  ⟨SlotModel.PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207691 : SlotModel.Site 0x207691 (PrepMap.sub32 0xc1) :=
  ⟨SlotModel.PrepMap.sub32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207693 : SlotModel.Site 0x207693 (FsRecovery.Inode.shr32 0xe9 0x1f) :=
  ⟨SlotModel.FsRecovery.Inode.shr32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207696 : SlotModel.Site 0x207696 (PrepPci.or32X 0x41 0xc8) :=
  ⟨SlotModel.PrepPci.or32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

end IngressFilter
end Kernel.Proofs.Direct
