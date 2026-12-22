import Kernel.Proofs.SlotModelForms

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip2047c9 : Site 0x2047c9 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2047ca : Site 0x2047ca (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2047cd : Site 0x2047cd (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2047ce : Site 0x2047ce (Form.push 0x50) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2047cf : Site 0x2047cf (Form.lea 0x48 1 (.base 5 (.d8 0xf0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2047d3 : Site 0x2047d3 (Form.lea 0x4c 0 (.base 5 (.d8 0xf4))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2047d7 : Site 0x2047d7 (Form.imm32 0xba 0x629300) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2047dc : Site 0x2047dc (Form.imm32X 0x41 0xb9 0x629400) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2047e2 : Site 0x2047e2 (Form.move 0x48 0xfb) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2047e5 : Site 0x2047e5 (Form.call 0xfffff726) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2047ea : Site 0x2047ea (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2047ed : Site 0x2047ed (Form.jcc 4 0xf) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2047ef : Site 0x2047ef (Form.add8 0x48 0xc4 8) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2047f3 : Site 0x2047f3 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2047f4 : Site 0x2047f4 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2047f5 : Site 0x2047f5 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip2047fe : Site 0x2047fe (Form.load32 7 (.base 5 (.d8 0xf4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204801 : Site 0x204801 (Form.imm32 0xb8 0xffffffff) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204806 : Site 0x204806 (Form.cmp64 0x48 0xc7) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204809 : Site 0x204809 (Form.jcc32 4 0xd9) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20480f : Site 0x20480f (Form.mulImm32 0x48 0xcf 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204816 : Site 0x204816 (Form.imm32 0xba 0xf000) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2048e8 : Site 0x2048e8 (Form.signed32 0x48 0xc0 0xfffffffe) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2048ef : Site 0x2048ef (Form.jmp32 0xfffffefb) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204969 : Site 0x204969 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20496a : Site 0x20496a (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20496d : Site 0x20496d (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20496e : Site 0x20496e (Form.push 0x50) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20496f : Site 0x20496f (Form.lea 0x48 1 (.base 5 (.d8 0xf0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204973 : Site 0x204973 (Form.lea 0x4c 0 (.base 5 (.d8 0xf4))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204977 : Site 0x204977 (Form.imm32 0xba 0x629300) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20497c : Site 0x20497c (Form.imm32X 0x41 0xb9 0x629400) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204982 : Site 0x204982 (Form.move 0x48 0xfb) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204985 : Site 0x204985 (Form.call 0xfffff586) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20498a : Site 0x20498a (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20498d : Site 0x20498d (Form.jcc 4 0xf) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20498f : Site 0x20498f (Form.add8 0x48 0xc4 8) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204993 : Site 0x204993 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204994 : Site 0x204994 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204995 : Site 0x204995 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip20499e : Site 0x20499e (Form.load32 1 (.base 5 (.d8 0xf4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2049a1 : Site 0x2049a1 (Form.imm32 0xb8 0xffffffff) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2049a6 : Site 0x2049a6 (Form.cmp64 0x48 0xc1) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2049a9 : Site 0x2049a9 (Form.jcc32 4 0xc3) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2049af : Site 0x2049af (Form.mulImm32 0x48 0xd1 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2049b6 : Site 0x2049b6 (Form.imm32 0xbe 0xf000) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204a72 : Site 0x204a72 (Form.signed32 0x48 0xc0 0xfffffffe) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204a79 : Site 0x204a79 (Form.jmp32 0xffffff11) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths
