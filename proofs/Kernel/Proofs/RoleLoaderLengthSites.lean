import Kernel.Proofs.DirectBytes

namespace Kernel.Proofs.Direct.RoleLoader
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip206ff0 : Site 0x206ff0 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ff1 : Site 0x206ff1 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ff4 : Site 0x206ff4 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ff6 : Site 0x206ff6 (Form.test64 0x48 0xf6) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206ff9 : Site 0x206ff9 (Form.jcc 4 0x16) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ffb : Site 0x206ffb (Form.nop [] (.sib 0 (some 0) 0 (.d8 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207004 : Site 0x207004 (Form.jcc 4 0xb) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207006 : Site 0x207006 (Form.inc64 0x48 0xc0) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207009 : Site 0x207009 (Form.cmp64 0x48 0xc6) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20700c : Site 0x20700c (Form.jcc 5 0xf2) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207011 : Site 0x207011 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207012 : Site 0x207012 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

macro "loader_strlen_start " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip206ff0
   · direct_guard [$args,*]
   direct_step ip206ff1
   direct_step ip206ff4
   reg_step ip206ff6 with [$args,*]
   direct_jcc ip206ff9 to 0x207011 else 0x206ffb
   direct_step ip206ffb))

macro "loader_strlen_next " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip207006 with [$args,*]
   byte_step ip207009 with [$args,*]
   direct_jcc ip20700c to 0x207000 else 0x20700e))

end Kernel.Proofs.Direct.RoleLoader
