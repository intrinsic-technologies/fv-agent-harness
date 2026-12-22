import Kernel.Proofs.DirectExtra

namespace Kernel.Proofs.Direct.UserCopy.Str
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip205dd2 : Site 0x205dd2 (Form.move 0x49 0xce) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205dd5 : Site 0x205dd5 (Form.move 0x49 0xd7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205dd8 : Site 0x205dd8 (Form.imm32 0xb8 0x20d210) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205de0 : Site 0x205de0 (Form.shr64 0x48 0xef 4) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205deb : Site 0x205deb (Form.xor32 0xdb) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip205ded : Site 0x205ded (Form.nop [] (.base 0 .none)) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205df0 : Site 0x205df0 (Form.lea 0x49 6 (.sib 15 (some 3) 0 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205df7 : Site 0x205df7 (Form.call 0x1d94) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip205dfc : Site 0x205dfc (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205dff : Site 0x205dff (Form.jcc 4 0x3f) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205e01 : Site 0x205e01 (Form.move 0x48 0xc1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205e04 : Site 0x205e04 (Form.shr64 0x48 0xe9 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205e08 : Site 0x205e08 (Form.imm64 0x48 0xba 0xffff800000000000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205e12 : Site 0x205e12 (Form.add64 0x48 0xc2) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205e15 : Site 0x205e15 (Form.test64 0x48 0xc9) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205e18 : Site 0x205e18 (Form.cmov64 0x48 4 0xd0) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205e1f : Site 0x205e1f (Form.load64 0x48 0 (.base 5 (.d8 0xd0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205e23 : Site 0x205e23 (Form.store8 1 (.sib 0 (some 3) 0 .none)) :=
  ⟨Form.store8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl (by decide), Form.store8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205e26 : Site 0x205e26 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip205e2d : Site 0x205e2d (Form.cmov64 0x4c 4 0xe3) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205e33 : Site 0x205e33 (Form.jcc 4 0x1b) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205e35 : Site 0x205e35 (Form.jmp8 0x2a) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip205e40 : Site 0x205e40 (Form.signed32 0x49 0xc4 0xfffffff2) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205e47 : Site 0x205e47 (Form.imm32 0xb8 1) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205e4e : Site 0x205e4e (Form.jcc 5 0x11) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205e50 : Site 0x205e50 (Form.inc64 0x48 0xc3) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205e53 : Site 0x205e53 (Form.cmp64 0x49 0xde) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205e56 : Site 0x205e56 (Form.jcc 5 0x98) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205e58 : Site 0x205e58 (Form.signed32 0x48 0xc0 0xffffffea) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205e5f : Site 0x205e5f (Form.jmp8 3) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip205e61 : Site 0x205e61 (Form.move 0x4c 0xe0) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

macro "str_begin " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_step ip205dd2
   direct_step ip205dd5
   direct_step ip205dd8))

macro "str_capture " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip205de0 with [$args,*]))

macro "str_init " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_step ip205deb
   direct_step ip205ded))

macro "str_user_address " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip205df0 with [$args,*]))

macro "str_lookup " "[" args:term,* "]" : tactic => `(tactic|
  (direct_call ip205df7 to 0x207b90 return 0x205dfc
   · direct_guard [$args,*]))

macro "str_check " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip205dfc with [$args,*]
   direct_jcc ip205dff to 0x205e40 else 0x205e01))

macro "str_kva " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip205e01
   reg_step ip205e04 with [$args,*]
   reg_step ip205e08 with [$args,*]
   reg_step ip205e12 with [$args,*]
   reg_step ip205e15 with [$args,*]
   reg_step ip205e18 with [$args,*]))

macro "str_dest " "[" args:term,* "]" : tactic => `(tactic|
  (read_step ip205e1f with [$args,*]
   · direct_guard [$args,*]
   byte_step ip205e23 with [$args,*]
   · direct_guard [$args,*]
   direct_step ip205e26))

macro "str_set_result " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip205e2d with [$args,*]))

macro "str_bad " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip205e40 with [$args,*]
   direct_step ip205e47))

macro "str_fault_jump " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_jcc ip205e4e to 0x205e61 else 0x205e50))

macro "str_advance " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip205e50 with [$args,*]
   byte_step ip205e53 with [$args,*]
   direct_jcc ip205e56 to 0x205df0 else 0x205e58))

macro "str_full " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip205e58 with [$args,*]
   direct_jump ip205e5f to 0x205e64))

macro "str_answer " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_step ip205e61))

end Kernel.Proofs.Direct.UserCopy.Str
