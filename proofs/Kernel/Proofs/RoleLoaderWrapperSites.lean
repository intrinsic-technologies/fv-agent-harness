import Kernel.Proofs.DirectRegs

namespace Kernel.Proofs.Direct.RoleLoader
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip208170 : Site 0x208170 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip208171 : Site 0x208171 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208174 : Site 0x208174 (Form.pushX 0x41 0x57) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208176 : Site 0x208176 (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208178 : Site 0x208178 (Form.pushX 0x41 0x54) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20817a : Site 0x20817a (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2081f0 : Site 0x2081f0 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2081f1 : Site 0x2081f1 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2081f4 : Site 0x2081f4 (Form.pushX 0x41 0x57) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2081f6 : Site 0x2081f6 (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2081f8 : Site 0x2081f8 (Form.pushX 0x41 0x54) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2081fa : Site 0x2081fa (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2081d9 : Site 0x2081d9 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2081da : Site 0x2081da (Form.popX 0x41 0x5c) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2081dc : Site 0x2081dc (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2081de : Site 0x2081de (Form.popX 0x41 0x5f) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2081e0 : Site 0x2081e0 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip208263 : Site 0x208263 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip208264 : Site 0x208264 (Form.popX 0x41 0x5c) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208266 : Site 0x208266 (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208268 : Site 0x208268 (Form.popX 0x41 0x5f) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20826a : Site 0x20826a (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2081e1 : Site 0x2081e1 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip20826b : Site 0x20826b (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

macro "role_pushes " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip208170
   · direct_guard [$args,*]
   direct_step ip208171
   reg_step ip208174 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip208176 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip208178 with [$args,*]
   · direct_guard [$args,*]
   direct_step ip20817a
   · direct_guard [$args,*]))

macro "pipe_pushes " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2081f0
   · direct_guard [$args,*]
   direct_step ip2081f1
   reg_step ip2081f4 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip2081f6 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip2081f8 with [$args,*]
   · direct_guard [$args,*]
   direct_step ip2081fa
   · direct_guard [$args,*]))

macro "role_pops " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2081d9
   · direct_guard [$args,*]
   reg_step ip2081da with [$args,*]
   · direct_guard [$args,*]
   reg_step ip2081dc with [$args,*]
   · direct_guard [$args,*]
   reg_step ip2081de with [$args,*]
   · direct_guard [$args,*]
   direct_step ip2081e0
   · direct_guard [$args,*]))

macro "pipe_pops " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip208263
   · direct_guard [$args,*]
   reg_step ip208264 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip208266 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip208268 with [$args,*]
   · direct_guard [$args,*]
   direct_step ip20826a
   · direct_guard [$args,*]))

end Kernel.Proofs.Direct.RoleLoader
