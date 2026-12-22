import Kernel.Proofs.DirectExtra

namespace Kernel.Proofs.Direct.RoleLoader
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip20160e : Site 0x20160e (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201611 : Site 0x201611 (Form.jcc32 5 0xa9) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201617 : Site 0x201617 (Form.storeImm 0x48 (.rip 0xf4f6) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201636 : Site 0x201636 (Form.imm32 0xbe 0x3f) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20163b : Site 0x20163b (Form.move 0x4c 0xf7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20163e : Site 0x20163e (Form.call 0x59ad) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20164a : Site 0x20164a (Form.jcc 7 0x64) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20164c : Site 0x20164c (Form.load64 0x48 1 (.rip 0xf4c5)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201653 : Site 0x201653 (Form.lea 0x48 2 (.sib 0 (some 1) 0 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201657 : Site 0x201657 (Form.addImm32 0x48 0xc2 0xfffff000) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20165e : Site 0x20165e (Form.cmpImm32 0x48 0xfa 0xffffefff) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201665 : Site 0x201665 (Form.jcc 2 0x49) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201667 : Site 0x201667 (Form.lea 0x48 7 (.base 1 (.d32 0x210b20))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20166e : Site 0x20166e (Form.move 0x4c 0xf6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201671 : Site 0x201671 (Form.move 0x48 0xc2) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201674 : Site 0x201674 (Form.move 0x49 0xc6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201677 : Site 0x201677 (Form.call 0x57e4) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20167c : Site 0x20167c (Form.load64 0x48 0 (.rip 0xf495)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201683 : Site 0x201683 (Form.storeImm8 0x42 (.sib 0 (some 14) 0 (.d32 0x210b20)) 0) :=
  ⟨Form.storeImm8_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20168c : Site 0x20168c (Form.load32 1 (.rip 0xf47e)) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201692 : Site 0x201692 (Form.store64 0x48 0 (.abs (some 1) 3 0x211b20)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20169a : Site 0x20169a (Form.add64 0x4c 0xf0) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20169d : Site 0x20169d (Form.inc64 0x48 0xc0) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2016a0 : Site 0x2016a0 (Form.store64 0x48 0 (.rip 0xf471)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2016aa : Site 0x2016aa (Form.store32 0 (.rip 0xf460)) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2016b0 : Site 0x2016b0 (Form.lea 0x48 6 (.base 5 (.d8 0xd8))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2016b4 : Site 0x2016b4 (Form.lea 0x48 2 (.base 5 (.d8 0xc0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2016b8 : Site 0x2016b8 (Form.move 0x48 0xdf) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2016bb : Site 0x2016bb (Form.call 0x10) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

macro "loader_validate_ok " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip20160e with [$args,*]
   direct_jcc32 ip201611 to 0x2016c0 else 0x201617))

macro "loader_zero_length " "[" args:term,* "]" : tactic => `(tactic|
  (refine Cert.storeRip ip201617 0x210b18 0x201622 0 (by decide +kernel) (by decide) (by decide +kernel) rfl ?_ ?_
   · direct_guard [$args,*]))

macro "loader_str_call " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip201636
   direct_step ip20163b
   direct_call ip20163e to 0x206ff0 return 0x201643
   · direct_guard [$args,*]))

macro "loader_arg_branch " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_jcc ip20164a to 0x2016b0 else 0x20164c))

macro "loader_arg_limit " "[" args:term,* "]" : tactic => `(tactic|
  (refine Cert.load64Rip ip20164c 0x210b18 0x201653 (by decide +kernel) (by decide) rfl ?_ ?_
   all_goals try direct_wide
   · direct_guard [$args,*]
   reg_step ip201653 with [$args,*]
   reg_step ip201657 with [$args,*]
   reg_step ip20165e with [$args,*]
   direct_jcc ip201665 to 0x2016b0 else 0x201667))

macro "loader_arg_copy " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip201667 with [$args,*]
   direct_step ip20166e
   direct_step ip201671
   direct_step ip201674
   direct_call ip201677 to 0x206e60 return 0x20167c
   · direct_guard [$args,*]))

macro "loader_arg_count " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2016aa
   · direct_guard [$args,*]))

macro "loader_commit_call " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip2016b0 with [$args,*]
   reg_step ip2016b4 with [$args,*]
   direct_step ip2016b8
   direct_call ip2016bb to 0x2016d0 return 0x2016c0
   · direct_guard [$args,*]))

end Kernel.Proofs.Direct.RoleLoader
