import Kernel.Proofs.DirectExtra

namespace Kernel.Proofs.Direct.RoleLoader
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip200e91 : Site 0x200e91 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip200e92 : Site 0x200e92 (Form.popX 0x41 0x5c) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200e94 : Site 0x200e94 (Form.popX 0x41 0x5d) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200e96 : Site 0x200e96 (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200e98 : Site 0x200e98 (Form.popX 0x41 0x5f) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200e9a : Site 0x200e9a (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip200e9b : Site 0x200e9b (Form.jmp32 0x5fc0) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

macro "loader_init_pops " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip200e91
   · direct_guard [$args,*]
   reg_step ip200e92 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip200e94 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip200e96 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip200e98 with [$args,*]
   · direct_guard [$args,*]
   direct_step ip200e9a
   · direct_guard [$args,*]))

macro "loader_init_copy " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_jump ip200e9b to 0x206e60))

end Kernel.Proofs.Direct.RoleLoader
