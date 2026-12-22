import Kernel.Proofs.DirectRegs

namespace Kernel.Proofs.Direct.UserMap
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip207b90 : Site 0x207b90 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207b91 : Site 0x207b91 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207b94 : Site 0x207b94 (Form.move32 0xf8) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207b96 : Site 0x207b96 (Form.load64 0x48 1 (.abs (some 0) 3 0x20d020)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207b9e : Site 0x207b9e (Form.load64 0x48 2 (.abs (some 0) 3 0x20d0a0)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207ba6 : Site 0x207ba6 (Form.move 0x48 0xf7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207ba9 : Site 0x207ba9 (Form.shr64 0x48 0xef 0x1a) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207bad : Site 0x207bad (Form.compare8 0x48 0xff 0x40) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207bb1 : Site 0x207bb1 (Form.jcc 5 0x7b) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207bb3 : Site 0x207bb3 (Form.load64 0x48 0 (.abs (some 0) 3 0x20d120)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207bbb : Site 0x207bbb (Form.lea 0x48 7 (.base 0 (.d32 0x3000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207bc2 : Site 0x207bc2 (Form.move 0x49 0xf8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207bc5 : Site 0x207bc5 (Form.shr64 0x49 0xe8 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207bc9 : Site 0x207bc9 (Form.imm64 0x49 0xb9 0xffff800000003000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207bd3 : Site 0x207bd3 (Form.add64 0x49 0xc1) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207bd6 : Site 0x207bd6 (Form.test64 0x4d 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207bd9 : Site 0x207bd9 (Form.cmov64 0x4c 4 0xcf) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207bdd : Site 0x207bdd (Form.imm64 0x48 0xb8 0xffffffff00000000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207be7 : Site 0x207be7 (Form.add64 0x48 0xf0) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207bea : Site 0x207bea (Form.shr64 0x48 0xe8 0xc) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207bee : Site 0x207bee (Form.load64 0x49 0 (.sib 9 (some 0) 3 .none)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207bf2 : Site 0x207bf2 (Form.move32 0xc7) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

macro "lookup_begin " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip207b90
   · direct_guard [$args,*]
   direct_step ip207b91
   reg_step ip207b94 with [$args,*]
   read_step ip207b96 with [$args,*]
   · direct_guard [$args,*]
   read_step ip207b9e with [$args,*]
   · direct_guard [$args,*]
   direct_step ip207ba6
   reg_step ip207ba9 with [$args,*]
   direct_step ip207bad
   direct_jcc ip207bb1 to 0x207c2e else 0x207bb3))

macro "lookup_pte " "[" args:term,* "]" : tactic => `(tactic|
  (read_step ip207bb3 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip207bbb with [$args,*]
   direct_step ip207bc2
   reg_step ip207bc5 with [$args,*]
   reg_step ip207bc9 with [$args,*]
   reg_step ip207bd3 with [$args,*]
   reg_step ip207bd6 with [$args,*]
   reg_step ip207bd9 with [$args,*]
   reg_step ip207bdd with [$args,*]
   reg_step ip207be7 with [$args,*]
   reg_step ip207bea with [$args,*]
   read_step ip207bee with [$args,*]
   · direct_guard [$args,*]
   reg_step ip207bf2 with [$args,*]))

end Kernel.Proofs.Direct.UserMap
