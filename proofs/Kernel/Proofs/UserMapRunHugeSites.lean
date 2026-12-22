import Kernel.Proofs.DirectExtra

namespace Kernel.Proofs.Direct.UserMap
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip207c2e : Site 0x207c2e (Form.move 0x48 0xf7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207c31 : Site 0x207c31 (Form.shr64 0x48 0xef 0x21) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207c35 : Site 0x207c35 (Form.jcc32 4 0xb2) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207c3b : Site 0x207c3b (Form.imm64 0x48 0xbf 0xfffffffe00000000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207c45 : Site 0x207c45 (Form.add64 0x48 0xf7) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207c48 : Site 0x207c48 (Form.shr64 0x48 0xef 0x15) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207c4c : Site 0x207c4c (Form.cmpImm32 0x48 0xfa 0x4000001) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207c53 : Site 0x207c53 (Form.jcc 3 0xd) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207c62 : Site 0x207c62 (Form.lea 0x4c 1 (.base 2 (.d32 0xfc000000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207c69 : Site 0x207c69 (Form.shr64 0x49 0xe9 0x15) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207c6d : Site 0x207c6d (Form.cmpImm32 0x49 0xf9 0x4000) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207c74 : Site 0x207c74 (Form.imm32X 0x41 0xb8 0x4000) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207c7a : Site 0x207c7a (Form.cmov64 0x4d 2 0xc1) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207c7e : Site 0x207c7e (Form.cmp64 0x4c 0xc7) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207c81 : Site 0x207c81 (Form.jcc 3 0x6a) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207c83 : Site 0x207c83 (Form.load64 0x48 0 (.abs (some 0) 3 0x20d120)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207c8b : Site 0x207c8b (Form.lea 0x4c 0 (.base 0 (.d32 0x23000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207c92 : Site 0x207c92 (Form.move 0x4d 0xc1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207c95 : Site 0x207c95 (Form.shr64 0x49 0xe9 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207c99 : Site 0x207c99 (Form.imm64 0x49 0xb9 0xffff800000003000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207ca3 : Site 0x207ca3 (Form.lea 0x4a 0 (.sib 0 (some 9) 0 (.d32 0x20000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207cab : Site 0x207cab (Form.cmov64 0x49 4 0xc0) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207caf : Site 0x207caf (Form.load64 0x48 7 (.sib 0 (some 7) 3 .none)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207cb3 : Site 0x207cb3 (Form.move32 0xf8) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207cbb : Site 0x207cbb (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207cc3 : Site 0x207cc3 (Form.jcc 5 0x38) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207cc5 : Site 0x207cc5 (Form.imm64 0x49 0xb8 0xffffffffff000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207cd2 : Site 0x207cd2 (Form.lea 0x4c 0 (.base 1 (.d32 0x4000000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207cd9 : Site 0x207cd9 (Form.cmp64 0x4c 0xc7) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207cdc : Site 0x207cdc (Form.jcc 2 0x1f) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207cde : Site 0x207cde (Form.lea 0x48 0 (.base 7 (.d32 0x200000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207ce5 : Site 0x207ce5 (Form.add64 0x48 0xca) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207ce8 : Site 0x207ce8 (Form.cmp64 0x48 0xd0) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207ceb : Site 0x207ceb (Form.jcc 6 4) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

macro "huge_begin " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip207c2e
   reg_step ip207c31 with [$args,*]
   direct_jcc32 ip207c35 to 0x207ced else 0x207c3b))

macro "huge_capacity " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip207c3b with [$args,*]
   reg_step ip207c45 with [$args,*]
   reg_step ip207c48 with [$args,*]
   reg_step ip207c4c with [$args,*]
   direct_jcc ip207c53 to 0x207c62 else 0x207c55))

macro "huge_limit " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip207c62 with [$args,*]
   reg_step ip207c69 with [$args,*]
   reg_step ip207c6d with [$args,*]
   extra_step ip207c74 with [$args,*]
   reg_step ip207c7a with [$args,*]
   byte_step ip207c7e with [$args,*]
   direct_jcc ip207c81 to 0x207ced else 0x207c83))

macro "huge_entry " "[" args:term,* "]" : tactic => `(tactic|
  (read_step ip207c83 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip207c8b with [$args,*]
   direct_step ip207c92
   reg_step ip207c95 with [$args,*]
   reg_step ip207c99 with [$args,*]
   reg_step ip207ca3 with [$args,*]
   reg_step ip207cab with [$args,*]
   read_step ip207caf with [$args,*]
   · direct_guard [$args,*]
   reg_step ip207cb3 with [$args,*]))

macro "huge_clear " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_step ip207cbb))

macro "huge_aligned " "[" args:term,* "]" : tactic => `(tactic|
  (direct_jcc ip207cc3 to 0x207cfd else 0x207cc5
   reg_step ip207cc5 with [$args,*]))

macro "huge_lower " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip207cd2 with [$args,*]
   byte_step ip207cd9 with [$args,*]
   direct_jcc ip207cdc to 0x207cfd else 0x207cde))

macro "huge_upper " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip207cde with [$args,*]
   reg_step ip207ce5 with [$args,*]
   byte_step ip207ce8 with [$args,*]
   direct_jcc ip207ceb to 0x207cf1 else 0x207ced))

end Kernel.Proofs.Direct.UserMap
