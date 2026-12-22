import Kernel.Proofs.DirectBytes

namespace Kernel.Proofs.Direct.RoleLoader
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip20812c : Site 0x20812c (Form.imm32 0xb9 0x3ef0000) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208138 : Site 0x208138 (Form.cmp64 0x48 0xc8) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20813b : Site 0x20813b (Form.jcc 5 0x25) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20813d : Site 0x20813d (Form.move 0x48 0xc1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208140 : Site 0x208140 (Form.shr64 0x48 0xe9 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208144 : Site 0x208144 (Form.imm64 0x48 0xbf 0xffff800000000000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20814e : Site 0x20814e (Form.add64 0x48 0xc7) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208151 : Site 0x208151 (Form.test64 0x48 0xc9) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208154 : Site 0x208154 (Form.cmov64 0x48 4 0xf8) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

macro "loader_offset " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_step ip20812c))

macro "loader_pa_cmp " "[" args:term,* "]" : tactic => `(tactic|
  (byte_step ip208138 with [$args,*]
   direct_jcc ip20813b to 0x208162 else 0x20813d))

macro "loader_private_addr " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip20813d
   reg_step ip208140 with [$args,*]
   reg_step ip208144 with [$args,*]
   reg_step ip20814e with [$args,*]
   reg_step ip208151 with [$args,*]
   reg_step ip208154 with [$args,*]))

end Kernel.Proofs.Direct.RoleLoader
