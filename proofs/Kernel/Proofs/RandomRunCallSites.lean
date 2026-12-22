import Kernel.Proofs.DirectExtra

namespace Kernel.Proofs.Direct.RandomRun
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip206bcd : Site 0x206bcd (Form.subImm8 0x48 0xec 0x48) :=
  ⟨Form.subImm8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206bd1 : Site 0x206bd1 (Form.move 0x49 0xd4) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206bd4 : Site 0x206bd4 (Form.move 0x49 0xf6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206bd7 : Site 0x206bd7 (Form.move 0x49 0xff) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206bda : Site 0x206bda (Form.cmpImm32 0x48 0xfa 0x1000) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206be1 : Site 0x206be1 (Form.imm32 0xbb 0x1000) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206be6 : Site 0x206be6 (Form.cmov64 0x48 2 0xda) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206bea : Site 0x206bea (Form.move 0x48 0xda) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206bed : Site 0x206bed (Form.imm32 0xb9 1) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206bf2 : Site 0x206bf2 (Form.call 0xffffec99) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206bf7 : Site 0x206bf7 (Form.move 0x48 0xc1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206bfa : Site 0x206bfa (Form.signed32 0x48 0xc0 0xfffffff2) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206c01 : Site 0x206c01 (Form.test64 0x48 0xc9) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206c04 : Site 0x206c04 (Form.jcc32 5 0xf5) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206c0a : Site 0x206c0a (Form.store64 0x4c 6 (.base 5 (.d8 0xd0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206c0e : Site 0x206c0e (Form.test64 0x4d 0xe4) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206c11 : Site 0x206c11 (Form.jcc 4 0x68) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206c35 : Site 0x206c35 (Form.move 0x4c 0xf7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206c38 : Site 0x206c38 (Form.inc64 0x49 0xc6) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206c3b : Site 0x206c3b (Form.store64 0x4c 6 (.rip 0x422d1e)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206c42 : Site 0x206c42 (Form.move 0x4c 0xe6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206c45 : Site 0x206c45 (Form.call 0xfffffc76) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206c7b : Site 0x206c7b (Form.load64 0x48 7 (.rip 0x422cde)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206c82 : Site 0x206c82 (Form.lea 0x48 0 (.base 7 (.d8 1))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206c86 : Site 0x206c86 (Form.store64 0x48 0 (.rip 0x422cd3)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206c8d : Site 0x206c8d (Form.lea 0x48 6 (.base 5 (.d8 0x90))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206c91 : Site 0x206c91 (Form.call 0xfffffc2a) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

macro "random_clamp " "[" args:term,* "]" : tactic => `(tactic|
  (extra_step ip206bcd with [$args,*]
   direct_step ip206bd1
   direct_step ip206bd4
   direct_step ip206bd7
   reg_step ip206bda with [$args,*]
   direct_step ip206be1
   reg_step ip206be6 with [$args,*]
   direct_step ip206bea
   direct_step ip206bed
   direct_call ip206bf2 to 0x205890 return 0x206bf7
   · direct_guard [$args,*]))

macro "random_access " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip206bf7
   reg_step ip206bfa with [$args,*]
   reg_step ip206c01 with [$args,*]
   direct_jcc32 ip206c04 to 0x206cff else 0x206c0a))

macro "random_check_length " "[" args:term,* "]" : tactic => `(tactic|
  (wide_step ip206c0a
   · direct_guard [$args,*]
   reg_step ip206c0e with [$args,*]
   direct_jcc ip206c11 to 0x206c7b else 0x206c13))

macro "random_step_block " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip206c35
   reg_step ip206c38 with [$args,*]
   refine Cert.store64Rip ip206c3b 0x629960 0x206c42 (by decide +kernel) (by decide) rfl ?_ ?_
   all_goals try direct_wide
   · direct_guard [$args,*]
   direct_step ip206c42
   direct_call ip206c45 to 0x2068c0 return 0x206c4a
   · direct_guard [$args,*]))

macro "random_rekey_block " "[" args:term,* "]" : tactic => `(tactic|
  (refine Cert.load64Rip ip206c7b 0x629960 0x206c82 (by decide +kernel) (by decide) rfl ?_ ?_
   all_goals try direct_wide
   · direct_guard [$args,*]
   reg_step ip206c82 with [$args,*]
   refine Cert.store64Rip ip206c86 0x629960 0x206c8d (by decide +kernel) (by decide) rfl ?_ ?_
   all_goals try direct_wide
   · direct_guard [$args,*]
   reg_step ip206c8d with [$args,*]
   direct_call ip206c91 to 0x2068c0 return 0x206c96
   · direct_guard [$args,*]))

end Kernel.Proofs.Direct.RandomRun
