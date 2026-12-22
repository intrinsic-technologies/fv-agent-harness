import Kernel.Proofs.DirectExtra

namespace Kernel.Proofs.Direct.RoleLoader
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip2016fd : Site 0x2016fd (Form.move 0x49 0xc4) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201700 : Site 0x201700 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201703 : Site 0x201703 (Form.jcc32 5 0x166) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201709 : Site 0x201709 (Form.store64 0x4c 6 (.base 5 (.d8 0xc8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20170d : Site 0x20170d (Form.imm64 0x49 0xbe 0x103ef0000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201717 : Site 0x201717 (Form.move 0x48 0xdf) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20171a : Site 0x20171a (Form.move 0x4c 0xf6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20171d : Site 0x20171d (Form.call 0x3cbe) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201722 : Site 0x201722 (Form.signed32 0x49 0xc4 0xfffffff4) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201729 : Site 0x201729 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20172c : Site 0x20172c (Form.jcc 5 0x79) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20172e : Site 0x20172e (Form.lea 0x4d 5 (.base 14 (.d32 0x1000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201735 : Site 0x201735 (Form.store64 0x4c 6 (.base 5 (.d8 0xd0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201739 : Site 0x201739 (Form.addImm32 0x49 0xc6 0xfefff) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201740 : Site 0x201740 (Form.lea 0x4d 7 (.base 13 (.d32 0xfffff000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201747 : Site 0x201747 (Form.cmp64 0x4d 0xf7) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20174a : Site 0x20174a (Form.jcc 7 0x1c) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20174c : Site 0x20174c (Form.move 0x48 0xdf) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20174f : Site 0x20174f (Form.move 0x4c 0xee) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201752 : Site 0x201752 (Form.call 0x3c89) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201757 : Site 0x201757 (Form.addImm32 0x49 0xc5 0x1000) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20175e : Site 0x20175e (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201761 : Site 0x201761 (Form.jcc 4 0xdd) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

macro "loader_loaded " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2016fd
   reg_step ip201700 with [$args,*]
   direct_jcc32 ip201703 to 0x20186f else 0x201709))

macro "loader_stack_mapped " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip201722 with [$args,*]
   reg_step ip201729 with [$args,*]
   direct_jcc ip20172c to 0x2017a7 else 0x20172e))

macro "loader_stack_test " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip201740 with [$args,*]
   byte_step ip201747 with [$args,*]
   direct_jcc ip20174a to 0x201768 else 0x20174c))

macro "loader_stack_back " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip201757 with [$args,*]
   reg_step ip20175e with [$args,*]
   direct_jcc ip201761 to 0x201740 else 0x201763))

end Kernel.Proofs.Direct.RoleLoader
