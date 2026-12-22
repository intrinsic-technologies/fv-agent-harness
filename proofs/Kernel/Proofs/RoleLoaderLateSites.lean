import Kernel.Proofs.DirectExtra

namespace Kernel.Proofs.Direct.RoleLoader
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip2080aa : Site 0x2080aa (Form.load32 0 (.rip 0x221240)) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2080b0 : Site 0x2080b0 (Form.mulImm32 0x48 0xc8 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2080bd : Site 0x2080bd (Form.store32 0 (.rip 0x57b1)) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2050b0 : Site 0x2050b0 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2050b1 : Site 0x2050b1 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2050b4 : Site 0x2050b4 (Form.move32 0xf8) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2050b6 : Site 0x2050b6 (Form.load64 0x48 0 (.abs (some 0) 3 0x20d120)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2050be : Site 0x2050be (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2050bf : Site 0x2050bf (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

macro "loader_cwd " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2080bd
   · direct_guard [$args,*]))

macro "loader_slot_entry " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2050b0
   · direct_guard [$args,*]
   direct_step ip2050b1
   reg_step ip2050b4 with [$args,*]))

macro "loader_slot_read " "[" args:term,* "]" : tactic => `(tactic|
  (read_step ip2050b6 with [$args,*]
   · direct_guard [$args,*]))

end Kernel.Proofs.Direct.RoleLoader
