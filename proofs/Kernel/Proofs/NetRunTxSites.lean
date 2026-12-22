import Kernel.Proofs.SlotModelForms

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Send
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip2094d0 : Site 0x2094d0 (Form.move 0x48 0xd3) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2094d3 : Site 0x2094d3 (Form.lea 0x48 1 (.base 2 (.d32 0xfffffa15))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2094da : Site 0x2094da (Form.signed32 0x48 0xc0 0xffffffea) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2094e1 : Site 0x2094e1 (Form.cmpImm32 0x48 0xf9 0xfffffa4b) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2094e8 : Site 0x2094e8 (Form.jcc32 2 0xca) :=
  ⟨Form.jcc32_ok _ _,
    Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2094ee : Site 0x2094ee (Form.move 0x48 0xf2) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2094f1 : Site 0x2094f1 (Form.imm32 0xbe 0x1620000) :=
  ⟨Form.imm32_ok _ _ (by decide),
    Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2094f6 : Site 0x2094f6 (Form.move 0x48 0xd9) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2094f9 : Site 0x2094f9 (Form.call 0xffffc472) :=
  ⟨Form.call_ok _,
    Form.call_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip2094fe : Site 0x2094fe (Form.move 0x48 0xc1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209501 : Site 0x209501 (Form.signed32 0x48 0xc0 0xfffffff2) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209508 : Site 0x209508 (Form.test64 0x48 0xc9) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20950b : Site 0x20950b (Form.jcc32 5 0xa7) :=
  ⟨Form.jcc32_ok _ _,
    Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209511 : Site 0x209511 (Form.imm32 0xbf 0x62a9c0) :=
  ⟨Form.imm32_ok _ _ (by decide),
    Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209516 : Site 0x209516 (Form.imm32 0xbe 0x1620000) :=
  ⟨Form.imm32_ok _ _ (by decide),
    Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20951b : Site 0x20951b (Form.move 0x48 0xda) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Send
