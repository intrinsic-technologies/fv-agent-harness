import Kernel.Proofs.LoaderBoundarySlot

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip200fbd : Site 0x200fbd (Form.move 0x48 0xdf) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,Form.move_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip200fc0 : Site 0x200fc0 (Form.call 0x465b) :=
  ⟨Form.call_ok _,Form.call_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip200fcc : Site 0x200fcc (Form.jcc 5 0xa) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip200fce : Site 0x200fce (Form.legacyStoreImm32 (.rip 0xc220) 0xffffffff) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.legacyStoreImm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip200fdf : Site 0x200fdf (Form.jcc 5 0x16) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip200fe1 : Site 0x200fe1 (Form.load64 0x48 7 (.rip 0xc028)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.load64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip200fe8 : Site 0x200fe8 (Form.call 0x64ff) :=
  ⟨Form.call_ok _,Form.call_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip200fed : Site 0x200fed (Form.legacyStoreImm32 (.rip 0xc1f9) 0xffffffff) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.legacyStoreImm32_local _ _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
