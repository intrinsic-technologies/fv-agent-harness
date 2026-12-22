import Kernel.Proofs.IngressRunSlotRegs
import Kernel.Proofs.FsRecoverySlotInodeForms
import Kernel.Proofs.IngressRunLogic
import Kernel.Proofs.RandomRunSlotCore
import Kernel.Proofs.UserCopyRunSlotLeaf

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace IngressFilter

theorem ip207737 : SlotModel.Site 0x207737 (PrepMap.cmpReg32X 0x41 0xfb) :=
  ⟨SlotModel.PrepMap.cmpReg32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20773a : SlotModel.Site 0x20773a (Form.jcc 3 0x3a) :=
  ⟨SlotModel.Form.jcc_ok _ _,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20773c : SlotModel.Site 0x20773c (PrepMap.lea32X 0x41 0 (.base 9 .none)) :=
  ⟨SlotModel.PrepMap.lea32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20773f : SlotModel.Site 0x20773f (PrepMap.sub32X 0x44 0xd8) :=
  ⟨SlotModel.PrepMap.sub32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207742 : SlotModel.Site 0x207742 (FsRecovery.Inode.shr32 0xe8 0x1f) :=
  ⟨SlotModel.FsRecovery.Inode.shr32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207745 : SlotModel.Site 0x207745 (Borrow.sub32Imm8 0xe8 0x1) :=
  ⟨SlotModel.Borrow.sub32Imm8_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20774d : SlotModel.Site 0x20774d (and32 0xc8) :=
  ⟨SlotModel.IngressFilter.and32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20774f : SlotModel.Site 0x20774f (PrepPci.shl32 0xe0 0x8) :=
  ⟨SlotModel.PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207752 : SlotModel.Site 0x207752 (PrepMap.add32X 0x41 0xc2) :=
  ⟨SlotModel.PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207755 : SlotModel.Site 0x207755 (PrepMap.lea32X 0x41 0 (.base 9 (.d8 0xff))) :=
  ⟨SlotModel.PrepMap.lea32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207759 : SlotModel.Site 0x207759 (PrepMap.sub32X 0x44 0xd8) :=
  ⟨SlotModel.PrepMap.sub32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20775c : SlotModel.Site 0x20775c (FsRecovery.Inode.shr32 0xe8 0x1f) :=
  ⟨SlotModel.FsRecovery.Inode.shr32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20775f : SlotModel.Site 0x20775f (Borrow.sub32Imm8 0xe8 0x1) :=
  ⟨SlotModel.Borrow.sub32Imm8_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207768 : SlotModel.Site 0x207768 (and32 0xc8) :=
  ⟨SlotModel.IngressFilter.and32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20776a : SlotModel.Site 0x20776a (PrepPci.shl32 0xe0 0x0) :=
  ⟨SlotModel.PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20776d : SlotModel.Site 0x20776d (PrepMap.add32X 0x41 0xc2) :=
  ⟨SlotModel.PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207770 : SlotModel.Site 0x207770 (PrepCert.Form.add32Imm8X 0x41 0xc3 0x2) :=
  ⟨SlotModel.PrepCert.Form.add32Imm8X_bus _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207774 : SlotModel.Site 0x207774 (Form.jmp8 0xc1) :=
  ⟨SlotModel.Form.jmp8_ok _,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207776 : SlotModel.Site 0x207776 (PrepMap.cmpReg32X 0x41 0xd3) :=
  ⟨SlotModel.PrepMap.cmpReg32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207779 : SlotModel.Site 0x207779 (Form.jcc 3 0x19) :=
  ⟨SlotModel.Form.jcc_ok _ _,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20777b : SlotModel.Site 0x20777b (PrepMap.lea32X 0x41 0 (.base 9 .none)) :=
  ⟨SlotModel.PrepMap.lea32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20777e : SlotModel.Site 0x20777e (PrepMap.sub32X 0x44 0xd8) :=
  ⟨SlotModel.PrepMap.sub32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207781 : SlotModel.Site 0x207781 (FsRecovery.Inode.shr32 0xe8 0x1f) :=
  ⟨SlotModel.FsRecovery.Inode.shr32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207784 : SlotModel.Site 0x207784 (Borrow.sub32Imm8 0xe8 0x1) :=
  ⟨SlotModel.Borrow.sub32Imm8_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20778c : SlotModel.Site 0x20778c (and32 0xc8) :=
  ⟨SlotModel.IngressFilter.and32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20778e : SlotModel.Site 0x20778e (PrepPci.shl32 0xe0 0x8) :=
  ⟨SlotModel.PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207791 : SlotModel.Site 0x207791 (PrepMap.add32X 0x41 0xc2) :=
  ⟨SlotModel.PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207794 : SlotModel.Site 0x207794 (PrepCert.Form.move32X 0x44 0xd0) :=
  ⟨SlotModel.PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207797 : SlotModel.Site 0x207797 (PrepPci.andEax 0xffff) :=
  ⟨SlotModel.PrepPci.andEax_ok _,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20779c : SlotModel.Site 0x20779c (UserAlloc.shr32X 0x41 0xea 0x10) :=
  ⟨SlotModel.UserAlloc.shr32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2077a0 : SlotModel.Site 0x2077a0 (PrepMap.add32X 0x41 0xc2) :=
  ⟨SlotModel.PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2077a3 : SlotModel.Site 0x2077a3 (PrepCert.Form.move32X 0x44 0xd0) :=
  ⟨SlotModel.PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2077a6 : SlotModel.Site 0x2077a6 (PrepPci.andEax 0xffff) :=
  ⟨SlotModel.PrepPci.andEax_ok _,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2077ab : SlotModel.Site 0x2077ab (UserAlloc.shr32X 0x41 0xea 0x10) :=
  ⟨SlotModel.UserAlloc.shr32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2077af : SlotModel.Site 0x2077af (PrepMap.add32X 0x41 0xc2) :=
  ⟨SlotModel.PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2077b2 : SlotModel.Site 0x2077b2 (UserCopy.not32X 0x41 0xd2) :=
  ⟨SlotModel.UserCopy.not32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2077b5 : SlotModel.Site 0x2077b5 (andImm32X 0x41 0xe2 0xffff) :=
  ⟨SlotModel.IngressFilter.andImm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2077bc : SlotModel.Site 0x2077bc (PrepPci.or32X 0x45 0xd0) :=
  ⟨SlotModel.PrepPci.or32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2077bf : SlotModel.Site 0x2077bf (Form.xor32 0xc0) :=
  ⟨SlotModel.Form.xor32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2077c1 : SlotModel.Site 0x2077c1 (PrepMap.test32X 0x45 0xc0) :=
  ⟨SlotModel.PrepMap.test32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2077c4 : SlotModel.Site 0x2077c4 (PrepCert.Form.setByte 4 0xc0) :=
  ⟨SlotModel.PrepParams.RegStep.direct (PrepCert.Form.setByte_raw _ _ rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2077c7 : SlotModel.Site 0x2077c7 (Form.xor32 0xc9) :=
  ⟨SlotModel.Form.xor32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2077c9 : SlotModel.Site 0x2077c9 (PrepCert.Form.xor32X 0x45 0xc0) :=
  ⟨SlotModel.PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2077cc : SlotModel.Site 0x2077cc (PrepCert.Form.xor32X 0x45 0xc9) :=
  ⟨SlotModel.PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2077cf : SlotModel.Site 0x2077cf (PrepCert.Form.xor32X 0x45 0xd2) :=
  ⟨SlotModel.PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2077d2 : SlotModel.Site 0x2077d2 Form.ret :=
  ⟨SlotModel.Form.ret_ok,
    Form.ret_local,by decide +kernel,by intro s t; rfl⟩

end IngressFilter
end Kernel.Proofs.Direct
