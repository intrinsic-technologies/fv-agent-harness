import Kernel.Proofs.IngressRunSlotRegs
import Kernel.Proofs.FsRecoverySlotForms
import Kernel.Proofs.IngressRunLogic

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace IngressFilter

theorem ip207570 : SlotModel.Site 0x207570 (PrepCert.Form.xor32X 0x45 0xc0) :=
  ⟨SlotModel.PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207578 : SlotModel.Site 0x207578 (Form.xor32 0xc8) :=
  ⟨SlotModel.Form.xor32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20757a : SlotModel.Site 0x20757a (PrepPci.or32X 0x41 0xc0) :=
  ⟨SlotModel.PrepPci.or32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207585 : SlotModel.Site 0x207585 (Form.xor32 0xc8) :=
  ⟨SlotModel.Form.xor32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207587 : SlotModel.Site 0x207587 (PrepPci.or32X 0x41 0xc0) :=
  ⟨SlotModel.PrepPci.or32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20758f : SlotModel.Site 0x20758f (Form.xor32 0xc8) :=
  ⟨SlotModel.Form.xor32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207591 : SlotModel.Site 0x207591 (PrepPci.or32X 0x41 0xc0) :=
  ⟨SlotModel.PrepPci.or32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20759c : SlotModel.Site 0x20759c (Form.xor32 0xc8) :=
  ⟨SlotModel.Form.xor32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20759e : SlotModel.Site 0x20759e (PrepPci.or32X 0x41 0xc0) :=
  ⟨SlotModel.PrepPci.or32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2075a5 : SlotModel.Site 0x2075a5 (PrepPci.shl32 0xe0 0x8) :=
  ⟨SlotModel.PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2075ac : SlotModel.Site 0x2075ac (PrepPci.or32 0xc8) :=
  ⟨SlotModel.PrepPci.or32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2075ae : SlotModel.Site 0x2075ae (xorEax 0x800) :=
  ⟨SlotModel.IngressFilter.xorEax_ok _,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2075b3 : SlotModel.Site 0x2075b3 (PrepPci.or32X 0x41 0xc0) :=
  ⟨SlotModel.PrepPci.or32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2075ba : SlotModel.Site 0x2075ba (xorImm8 0xf0 0x45) :=
  ⟨SlotModel.IngressFilter.xorImm8_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2075bd : SlotModel.Site 0x2075bd (PrepPci.or32X 0x41 0xc0) :=
  ⟨SlotModel.PrepPci.or32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2075c4 : SlotModel.Site 0x2075c4 (PrepPci.shl32 0xe0 0x8) :=
  ⟨SlotModel.PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2075cb : SlotModel.Site 0x2075cb (PrepPci.or32 0xc8) :=
  ⟨SlotModel.PrepPci.or32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2075cd : SlotModel.Site 0x2075cd (PrepPci.andEax 0x3fff) :=
  ⟨SlotModel.PrepPci.andEax_ok _,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2075d2 : SlotModel.Site 0x2075d2 (PrepPci.or32X 0x41 0xc0) :=
  ⟨SlotModel.PrepPci.or32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2075d9 : SlotModel.Site 0x2075d9 (xorImm8 0xf0 0x6) :=
  ⟨SlotModel.IngressFilter.xorImm8_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2075dc : SlotModel.Site 0x2075dc (PrepPci.or32X 0x41 0xc0) :=
  ⟨SlotModel.PrepPci.or32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2075e3 : SlotModel.Site 0x2075e3 (PrepPci.shl32 0xe0 0x8) :=
  ⟨SlotModel.PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2075ea : SlotModel.Site 0x2075ea (PrepPci.or32 0xc8) :=
  ⟨SlotModel.PrepPci.or32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2075ec : SlotModel.Site 0x2075ec (PrepPci.shl32 0xe0 0x8) :=
  ⟨SlotModel.PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2075f3 : SlotModel.Site 0x2075f3 (PrepPci.or32 0xc8) :=
  ⟨SlotModel.PrepPci.or32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2075f5 : SlotModel.Site 0x2075f5 (PrepPci.shl32 0xe0 0x8) :=
  ⟨SlotModel.PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2075fc : SlotModel.Site 0x2075fc (PrepPci.or32 0xc8) :=
  ⟨SlotModel.PrepPci.or32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207601 : SlotModel.Site 0x207601 (Form.xor32 0xc8) :=
  ⟨SlotModel.Form.xor32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207603 : SlotModel.Site 0x207603 (PrepPci.or32X 0x41 0xc0) :=
  ⟨SlotModel.PrepPci.or32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20760a : SlotModel.Site 0x20760a (PrepPci.shl32 0xe0 0x8) :=
  ⟨SlotModel.PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207611 : SlotModel.Site 0x207611 (PrepPci.or32 0xc8) :=
  ⟨SlotModel.PrepPci.or32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207613 : SlotModel.Site 0x207613 (PrepPci.shl32 0xe0 0x8) :=
  ⟨SlotModel.PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20761a : SlotModel.Site 0x20761a (PrepPci.or32 0xc8) :=
  ⟨SlotModel.PrepPci.or32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20761c : SlotModel.Site 0x20761c (PrepPci.shl32 0xe0 0x8) :=
  ⟨SlotModel.PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207623 : SlotModel.Site 0x207623 (PrepPci.or32 0xc8) :=
  ⟨SlotModel.PrepPci.or32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207628 : SlotModel.Site 0x207628 (Form.xor32 0xc8) :=
  ⟨SlotModel.Form.xor32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20762a : SlotModel.Site 0x20762a (PrepPci.or32X 0x41 0xc0) :=
  ⟨SlotModel.PrepPci.or32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207631 : SlotModel.Site 0x207631 (PrepPci.shl32 0xe0 0x8) :=
  ⟨SlotModel.PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207638 : SlotModel.Site 0x207638 (PrepPci.or32 0xc8) :=
  ⟨SlotModel.PrepPci.or32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20763e : SlotModel.Site 0x20763e (Form.xor32 0xc8) :=
  ⟨SlotModel.Form.xor32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207640 : SlotModel.Site 0x207640 (PrepPci.or32X 0x41 0xc0) :=
  ⟨SlotModel.PrepPci.or32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

end IngressFilter
end Kernel.Proofs.Direct
