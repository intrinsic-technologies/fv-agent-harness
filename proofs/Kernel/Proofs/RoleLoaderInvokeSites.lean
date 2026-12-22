import Kernel.Proofs.DirectExtra

namespace Kernel.Proofs.Direct.RoleLoader
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip20819f : Site 0x20819f (Form.move 0x48 0xd3) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2081a5 : Site 0x2081a5 (Form.move32 0xce) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2081b0 : Site 0x2081b0 (Form.call 0xffff8c2b) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2081b8 : Site 0x2081b8 (Form.mulImm32 0x48 0xc0 0x390) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2081bf : Site 0x2081bf (Form.lea 0x48 7 (.base 0 (.d32 0x20d210))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2081cc : Site 0x2081cc (Form.move 0x48 0xd9) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2081cf : Site 0x2081cf (Form.call 0xffff940c) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2081d4 : Site 0x2081d4 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2081d7 : Site 0x2081d7 (Form.jcc 5 9) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

macro "loader_name " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_step ip20819f))

macro "loader_uid " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip2081a5 with [$args,*]))

macro "loader_init_call " "[" args:term,* "]" : tactic => `(tactic|
  (direct_call ip2081b0 to 0x200de0 return 0x2081b5
   · direct_guard [$args,*]))

macro "loader_proc_ptr " "[" args:term,* "]" : tactic => `(tactic|
  (extra_step ip2081b8 with [$args,*]
   reg_step ip2081bf with [$args,*]))

macro "loader_image_call " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2081cc
   direct_call ip2081cf to 0x2015e0 return 0x2081d4
   · direct_guard [$args,*]))

end Kernel.Proofs.Direct.RoleLoader
