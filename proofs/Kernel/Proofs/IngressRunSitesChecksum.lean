import Kernel.Proofs.IngressRunSlotRegs
import Kernel.Proofs.IngressRunLogic
import Kernel.Proofs.LoaderBoundaryPid
import Kernel.Proofs.RandomRunSlotCore
import Kernel.Proofs.UserCopyRunSlotLeaf

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace IngressFilter

theorem ip207699 : SlotModel.Site 0x207699 (PrepCert.Form.xor32X 0x45 0xd2) :=
  ⟨SlotModel.PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20769c : SlotModel.Site 0x20769c (Form.imm32 0xb9 0xe) :=
  ⟨SlotModel.Form.imm32_ok _ _ (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2076a5 : SlotModel.Site 0x2076a5 (PrepPci.shl32 0xe0 0x8) :=
  ⟨SlotModel.PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2076a8 : SlotModel.Site 0x2076a8 (PrepMap.add32X 0x41 0xc2) :=
  ⟨SlotModel.PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2076b0 : SlotModel.Site 0x2076b0 (PrepMap.add32X 0x41 0xc2) :=
  ⟨SlotModel.PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2076b3 : SlotModel.Site 0x2076b3 (PrepMap.add32Imm8 0xc1 0x2) :=
  ⟨SlotModel.PrepMap.add32Imm8_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2076b6 : SlotModel.Site 0x2076b6 (Form.cmp32 0xf9 0x22) :=
  ⟨SlotModel.Form.cmp32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2076b9 : SlotModel.Site 0x2076b9 (Form.jcc 2 0xe6) :=
  ⟨SlotModel.Form.jcc_ok _ _,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2076bb : SlotModel.Site 0x2076bb (PrepCert.Form.move32X 0x44 0xd0) :=
  ⟨SlotModel.PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2076be : SlotModel.Site 0x2076be (PrepPci.andEax 0xffff) :=
  ⟨SlotModel.PrepPci.andEax_ok _,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2076c3 : SlotModel.Site 0x2076c3 (UserAlloc.shr32X 0x41 0xea 0x10) :=
  ⟨SlotModel.UserAlloc.shr32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2076c7 : SlotModel.Site 0x2076c7 (PrepMap.add32X 0x41 0xc2) :=
  ⟨SlotModel.PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2076ca : SlotModel.Site 0x2076ca (PrepCert.Form.move32X 0x44 0xd0) :=
  ⟨SlotModel.PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2076cd : SlotModel.Site 0x2076cd (PrepPci.andEax 0xffff) :=
  ⟨SlotModel.PrepPci.andEax_ok _,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2076d2 : SlotModel.Site 0x2076d2 (UserAlloc.shr32X 0x41 0xea 0x10) :=
  ⟨SlotModel.UserAlloc.shr32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2076d6 : SlotModel.Site 0x2076d6 (PrepMap.add32X 0x41 0xc2) :=
  ⟨SlotModel.PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2076d9 : SlotModel.Site 0x2076d9 (UserCopy.not32X 0x41 0xd2) :=
  ⟨SlotModel.UserCopy.not32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2076dc : SlotModel.Site 0x2076dc (andImm32X 0x41 0xe2 0xffff) :=
  ⟨SlotModel.IngressFilter.andImm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2076e3 : SlotModel.Site 0x2076e3 (PrepPci.or32X 0x45 0xd0) :=
  ⟨SlotModel.PrepPci.or32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2076e6 : SlotModel.Site 0x2076e6 (PrepMap.lea32X 0x45 2 (.base 11 (.d8 0x6))) :=
  ⟨SlotModel.PrepMap.lea32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2076ee : SlotModel.Site 0x2076ee (PrepPci.shl32 0xe0 0x8) :=
  ⟨SlotModel.PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2076f5 : SlotModel.Site 0x2076f5 (PrepPci.or32 0xc8) :=
  ⟨SlotModel.PrepPci.or32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2076f7 : SlotModel.Site 0x2076f7 (PrepMap.add32X 0x41 0xc2) :=
  ⟨SlotModel.PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2076fe : SlotModel.Site 0x2076fe (PrepPci.shl32 0xe0 0x8) :=
  ⟨SlotModel.PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207705 : SlotModel.Site 0x207705 (PrepPci.or32 0xc8) :=
  ⟨SlotModel.PrepPci.or32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207707 : SlotModel.Site 0x207707 (PrepMap.add32X 0x41 0xc2) :=
  ⟨SlotModel.PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20770e : SlotModel.Site 0x20770e (PrepPci.shl32 0xe0 0x8) :=
  ⟨SlotModel.PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207715 : SlotModel.Site 0x207715 (PrepPci.or32 0xc8) :=
  ⟨SlotModel.PrepPci.or32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207717 : SlotModel.Site 0x207717 (PrepMap.add32X 0x41 0xc2) :=
  ⟨SlotModel.PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20771e : SlotModel.Site 0x20771e (PrepPci.shl32 0xe0 0x8) :=
  ⟨SlotModel.PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207725 : SlotModel.Site 0x207725 (PrepPci.or32 0xc8) :=
  ⟨SlotModel.PrepPci.or32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207727 : SlotModel.Site 0x207727 (PrepMap.add32X 0x41 0xc2) :=
  ⟨SlotModel.PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20772a : SlotModel.Site 0x20772a (PrepMap.lea32X 0x45 1 (.base 11 (.d8 0x21))) :=
  ⟨SlotModel.PrepMap.lea32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20772e : SlotModel.Site 0x20772e (Form.imm32X 0x41 0xbb 0x22) :=
  ⟨SlotModel.Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207734 : SlotModel.Site 0x207734 (PrepMap.lea32 7 (.base 2 (.d8 0xff))) :=
  ⟨SlotModel.PrepMap.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

end IngressFilter
end Kernel.Proofs.Direct
