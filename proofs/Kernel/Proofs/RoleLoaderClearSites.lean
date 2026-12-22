import Kernel.Proofs.DirectExtra

namespace Kernel.Proofs.Direct.RoleLoader
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip200ded : Site 0x200ded (Form.push 0x50) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip200dee : Site 0x200dee (Form.store32X 0x44 0 (.base 5 (.d8 0xd0))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200df2 : Site 0x200df2 (Form.store32 1 (.base 5 (.d8 0xd4))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200dfe : Site 0x200dfe (Form.move32 0xf8) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip200e00 : Site 0x200e00 (Form.mulImm32 0x4c 0xf8 0x390) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip200e07 : Site 0x200e07 (Form.lea 0x49 3 (.base 15 (.d32 0x20d210))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip200e0e : Site 0x200e0e (Form.imm32 0xba 0x390) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200e13 : Site 0x200e13 (Form.move 0x48 0xdf) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200e16 : Site 0x200e16 (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip200e18 : Site 0x200e18 (Form.call 0x60d3) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

macro "loader_save_perms " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip200ded
   · direct_guard [$args,*]
   extra_step ip200dee with [$args,*]
   · direct_guard [$args,*]
   direct_step ip200df2
   · direct_guard [$args,*]))

macro "loader_clear_args " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip200dfe with [$args,*]
   extra_step ip200e00 with [$args,*]
   reg_step ip200e07 with [$args,*]
   direct_step ip200e0e
   direct_step ip200e13
   direct_step ip200e16
   direct_call ip200e18 to 0x206ef0 return 0x200e1d
   · direct_guard [$args,*]))

end Kernel.Proofs.Direct.RoleLoader
