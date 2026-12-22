import Kernel.Proofs.FamilyVectorIOSlotSites
import Kernel.Proofs.NanoTimeSlotForms

namespace Kernel.Proofs.Direct.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip204ea7 : Site 0x204ea7 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204ea8 : Site 0x204ea8 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204eab : Site 0x204eab (Form.pushX 0x41 0x57) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204ead : Site 0x204ead (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204eaf : Site 0x204eaf (Form.pushX 0x41 0x55) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204eb1 : Site 0x204eb1 (Form.pushX 0x41 0x54) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204eb3 : Site 0x204eb3 (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204eb4 : Site 0x204eb4 (Form.subImm8 0x48 0xec 0x38) :=
  ⟨Form.subImm8_ok _ _ _ (by unfold RexWPrefix; decide) (by decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204eb8 : Site 0x204eb8 (Form.legacyStoreImm8 (.rip 0x424540) 0) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204ebf : Site 0x204ebf (Form.imm32X 0x41 0xbe 0xff) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204ec5 : Site 0x204ec5 (Form.test32 0xc9) :=
  ⟨Form.test32_ok _ rfl, Form.test32_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204ec7 : Site 0x204ec7 (Form.jcc 5 0x0d) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204ec9 : Site 0x204ec9 (Form.legacyStoreImm8 (.rip 0x42452e) 0x2f) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204ed0 : Site 0x204ed0 (Form.imm32X 0x41 0xbe 0xfe) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204ed6 : Site 0x204ed6 (Form.signed32 0x48 0xc0 0xffffffea) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204edd : Site 0x204edd (Form.test32 0xc9) :=
  ⟨Form.test32_ok _ rfl, Form.test32_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204edf : Site 0x204edf (Form.setByte 4 0xc3) :=
  ⟨Form.setByte_ok _ _ (by decide) (by decide), Form.setByte_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204ee2 : Site 0x204ee2 (Form.jcc32 4 0xd8) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204ee8 : Site 0x204ee8 (Form.store64 0x48 2 (.base 5 (.d8 0xc0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204eec : Site 0x204eec (Form.store64 0x48 7 (.base 5 (.d8 0xb8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204ef0 : Site 0x204ef0 (Form.store64 0x48 6 (.base 5 (.d8 0xb0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204ef4 : Site 0x204ef4 (Form.imm32X 0x41 0xbf 0x100) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204efa : Site 0x204efa (Form.store64 0x4c 6 (.base 5 (.d8 0xc8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204efe : Site 0x204efe (Form.nop2) :=
  ⟨Form.nop2_ok, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204fc0 : Site 0x204fc0 (Form.store64 0x4c 6 (.base 5 (.d8 0xc8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204fc4 : Site 0x204fc4 (Form.testF6 .legacy 0xc3 1) :=
  ⟨Form.testF6_ok _ _ _ (by decide) (by decide) (by decide), Form.testF6_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204fc7 : Site 0x204fc7 (Form.jcc 4 0x37) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204fc9 : Site 0x204fc9 (Form.imm32X 0x41 0xbd 0x100) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204fcf : Site 0x204fcf (Form.subLoad64 0x4c 5 (.base 5 (.d8 0xc8))) :=
  ⟨Form.subLoad64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.subLoad64_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204fd3 : Site 0x204fd3 (Form.signed32 0x48 0xc0 0xffffffea) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204fda : Site 0x204fda (Form.cmp64 0x49 0xd5) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204fdd : Site 0x204fdd (Form.jcc 7 0x21) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204fdf : Site 0x204fdf (Form.load64 0x48 0 (.base 5 (.d8 0xc8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204fe3 : Site 0x204fe3 (Form.lea 0x48 2 (.base 0 (.d32 0x629300))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204fea : Site 0x204fea (Form.move 0x4c 0xe9) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204fed : Site 0x204fed (Form.call 0xb9e) :=
  ⟨Form.call_ok _, Form.call_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204ff2 : Site 0x204ff2 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204ff5 : Site 0x204ff5 (Form.signed32 0x48 0xc0 0xfffffff2) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204ffc : Site 0x204ffc (Form.cmov64 0x49 4 0xc5) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip205000 : Site 0x205000 (Form.add8 0x48 0xc4 0x38) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) (by decide) (by decide), Form.add8_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip205004 : Site 0x205004 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip205005 : Site 0x205005 (Form.popX 0x41 0x5c) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip205007 : Site 0x205007 (Form.popX 0x41 0x5d) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip205009 : Site 0x205009 (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip20500b : Site 0x20500b (Form.popX 0x41 0x5f) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip20500d : Site 0x20500d (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip20500e : Site 0x20500e (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local,
    by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.ProcessRun

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule ProcessRun.ip204ea7
slot_rule ProcessRun.ip204ea8
slot_rule ProcessRun.ip204eab
slot_rule ProcessRun.ip204ead
slot_rule ProcessRun.ip204eaf
slot_rule ProcessRun.ip204eb1
slot_rule ProcessRun.ip204eb3
slot_rule ProcessRun.ip204eb4
slot_rule ProcessRun.ip204eb8
slot_rule ProcessRun.ip204ebf
slot_rule ProcessRun.ip204ec5
slot_rule ProcessRun.ip204ec7
slot_rule ProcessRun.ip204ec9
slot_rule ProcessRun.ip204ed0
slot_rule ProcessRun.ip204ed6
slot_rule ProcessRun.ip204edd
slot_rule ProcessRun.ip204edf
slot_rule ProcessRun.ip204ee2
slot_rule ProcessRun.ip204ee8
slot_rule ProcessRun.ip204eec
slot_rule ProcessRun.ip204ef0
slot_rule ProcessRun.ip204ef4
slot_rule ProcessRun.ip204efa
slot_rule ProcessRun.ip204efe
slot_rule ProcessRun.ip204fc0
slot_rule ProcessRun.ip204fc4
slot_rule ProcessRun.ip204fc7
slot_rule ProcessRun.ip204fc9
slot_rule ProcessRun.ip204fcf
slot_rule ProcessRun.ip204fd3
slot_rule ProcessRun.ip204fda
slot_rule ProcessRun.ip204fdd
slot_rule ProcessRun.ip204fdf
slot_rule ProcessRun.ip204fe3
slot_rule ProcessRun.ip204fea
slot_rule ProcessRun.ip204fed
slot_rule ProcessRun.ip204ff2
slot_rule ProcessRun.ip204ff5
slot_rule ProcessRun.ip204ffc
slot_rule ProcessRun.ip205000
slot_rule ProcessRun.ip205004
slot_rule ProcessRun.ip205005
slot_rule ProcessRun.ip205007
slot_rule ProcessRun.ip205009
slot_rule ProcessRun.ip20500b
slot_rule ProcessRun.ip20500d
slot_rule ProcessRun.ip20500e
end Kernel.Proofs.Direct.SlotModel
