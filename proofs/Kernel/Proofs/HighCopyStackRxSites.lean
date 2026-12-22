import Kernel.Proofs.PrepMapRegs
import Kernel.Proofs.SlotModelForms

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

slot_rule PrepMap.cmov32_ok

namespace HighCopy.Rx

theorem ip2097c5 : Site 0x2097c5 (Form.load64 0x48 0 (.base 5 (.d8 0xd0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2097c9 : Site 0x2097c9 (Form.cmp64 0x48 0xc3) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2097cc : Site 0x2097cc (Direct.PrepMap.cmov32 7 0xd8) :=
  ⟨PrepMap.cmov32_ok _ _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2097d2 : Site 0x2097d2 (Form.load64 0x48 7 (.base 5 (.d8 0xc8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2097d6 : Site 0x2097d6 (Form.load64 0x48 6 (.base 5 (.d8 0xc0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2097da : Site 0x2097da (Form.move 0x4c 0xe2) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2097dd : Site 0x2097dd (Form.move 0x48 0xd9) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2097e0 : Site 0x2097e0 (Form.call 0xffffc3ab) :=
  ⟨Form.call_ok _,Form.call_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip2097e5 : Site 0x2097e5 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2097e8 : Site 0x2097e8 (Form.signed32 0x48 0xc0 0xfffffff2) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2097ef : Site 0x2097ef (Form.cmov64 0x48 4 0xc3) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2097f3 : Site 0x2097f3 (Form.jmp8 0x22) :=
  ⟨Form.jmp8_ok _,Form.jmp8_local _,by decide +kernel,by intro s t; rfl⟩

end HighCopy.Rx
end Kernel.Proofs.Direct.SlotModel
