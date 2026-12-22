import Kernel.Proofs.DirectRegs

namespace Kernel.Proofs.Direct.Schedule
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip20815d : Site 0x20815d (Form.call 0xfffff073) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2071d5 : Site 0x2071d5 (Form.signed32 0x48 0xc4 0x123ff50) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2071dc : Site 0x2071dc (Form.move 0x48 0xe7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2071df : Site 0x2071df (Form.call 0xffffaebc) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2020a0 : Site 0x2020a0 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2020a1 : Site 0x2020a1 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2020a4 : Site 0x2020a4 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201f30 : Site 0x201f30 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201f31 : Site 0x201f31 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201f34 : Site 0x201f34 (Form.pushX 0x41 0x57) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201f36 : Site 0x201f36 (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201f38 : Site 0x201f38 (Form.pushX 0x41 0x54) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201f3a : Site 0x201f3a (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201f3b : Site 0x201f3b (Form.move 0x48 0xfb) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201f3e : Site 0x201f3e (Form.call 0x65cd) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2020b0 : Site 0x2020b0 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2020b1 : Site 0x2020b1 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2020b4 : Site 0x2020b4 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2020b6 : Site 0x2020b6 (Form.nop [0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2020c0 : Site 0x2020c0 (Form.load64 0x48 1 (.sib 6 (some 0) 3 .none)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2020c4 : Site 0x2020c4 (Form.store64 0x48 1 (.sib 7 (some 0) 3 (.d32 0x200))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2020cc : Site 0x2020cc (Form.inc64 0x48 0xc0) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2020cf : Site 0x2020cf (Form.compare8 0x48 0xf8 0x16) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2020d3 : Site 0x2020d3 (Form.jcc 5 0xeb) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2020d5 : Site 0x2020d5 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2020d6 : Site 0x2020d6 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip201fc1 : Site 0x201fc1 (Form.lea 0x49 0 (.sib 12 none 0 (.d32 0x20d410))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201fc9 : Site 0x201fc9 (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201fcb : Site 0x201fcb (Form.nop [] (.sib 0 (some 0) 0 (.d8 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201fd0 : Site 0x201fd0 (Form.load64 0x48 2 (.sib 0 (some 1) 3 .none)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201fd4 : Site 0x201fd4 (Form.store64 0x48 2 (.sib 3 (some 1) 3 .none)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201fd8 : Site 0x201fd8 (Form.inc64 0x48 0xc1) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201fdb : Site 0x201fdb (Form.compare8 0x48 0xf9 0x16) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201fdf : Site 0x201fdf (Form.jcc 5 0xef) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

macro "schedule_start " "[" args:term,* "]" : tactic => `(tactic|
  (direct_call ip20815d to 0x2071d5 return 0x208162
   · direct_guard [$args,*]
   reg_step ip2071d5 with [$args,*]
   direct_step ip2071dc
   direct_call ip2071df to 0x2020a0 return 0x2071e4
   · direct_guard [$args,*]
   direct_step ip2020a0
   · direct_guard [$args,*]
   direct_step ip2020a1
   direct_step ip2020a4
   · direct_guard [$args,*]))

macro "schedule_call " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip201f30
   · direct_guard [$args,*]
   direct_step ip201f31
   reg_step ip201f34 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip201f36 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip201f38 with [$args,*]
   · direct_guard [$args,*]
   direct_step ip201f3a
   · direct_guard [$args,*]
   direct_step ip201f3b
   direct_call ip201f3e to 0x208510 return 0x201f43
   · direct_guard [$args,*]))

macro "schedule_save " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2020b0
   · direct_guard [$args,*]
   direct_step ip2020b1
   direct_step ip2020b4
   direct_step ip2020b6))

end Kernel.Proofs.Direct.Schedule
