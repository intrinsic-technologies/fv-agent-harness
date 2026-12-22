import Kernel.Proofs.NetRunLegacy

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip208691 : Site 0x208691 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide),
    Form.push_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip208692 : Site 0x208692 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208695 : Site 0x208695 (Form.pushX 0x41 0x57) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208697 : Site 0x208697 (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208699 : Site 0x208699 (Form.pushX 0x41 0x55) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20869b : Site 0x20869b (Form.pushX 0x41 0x54) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20869d : Site 0x20869d (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide),
    Form.push_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip20869e : Site 0x20869e (Form.subImm32 0x48 0xec 0x128) :=
  ⟨Form.subImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.subImm32_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2086a5 : Site 0x2086a5 (Form.move 0x49 0xcc) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2086a8 : Site 0x2086a8 (Form.move 0x49 0xd5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2086ab : Site 0x2086ab (Form.move 0x48 0xf3) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2086ae : Site 0x2086ae (Form.move 0x49 0xfe) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2086b1 : Site 0x2086b1 (Form.lea 0x4c 7 (.abs (some 2) 3 0)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2086b9 : Site 0x2086b9 (Form.lea 0x48 6 (.base 5 (.d32 0xfffffeb0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2086c0 : Site 0x2086c0 (Form.move 0x48 0xda) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2086c3 : Site 0x2086c3 (Form.move 0x4c 0xf9) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2086c6 : Site 0x2086c6 (Form.call 0xffffd2a5) :=
  ⟨Form.call_ok _,
    Form.call_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip2088a1 : Site 0x2088a1 (Form.call 0xffffd2ea) :=
  ⟨Form.call_ok _,
    Form.call_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip2088b4 : Site 0x2088b4 (Form.addImm32 0x48 0xc4 0x128) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2088bb : Site 0x2088bb (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide),
    Form.pop_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip2088bc : Site 0x2088bc (Form.popX 0x41 0x5c) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    Form.popX_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2088be : Site 0x2088be (Form.popX 0x41 0x5d) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    Form.popX_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2088c0 : Site 0x2088c0 (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    Form.popX_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2088c2 : Site 0x2088c2 (Form.popX 0x41 0x5f) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    Form.popX_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2088c4 : Site 0x2088c4 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide),
    Form.pop_local _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
