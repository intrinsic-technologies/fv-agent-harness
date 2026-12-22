import Kernel.Proofs.DirectExtra

namespace Kernel.Proofs.Direct.UserCopy
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip207d00 : Site 0x207d00 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207d01 : Site 0x207d01 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207d04 : Site 0x207d04 (Form.move 0x48 0xf0) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207d07 : Site 0x207d07 (Form.shr64 0x48 0xe8 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207d0b : Site 0x207d0b (Form.move32 0xff) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207d0d : Site 0x207d0d (Form.jcc32 4 0x96) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207d13 : Site 0x207d13 (Form.imm64 0x48 0xb8 0x104000000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207d1d : Site 0x207d1d (Form.cmp64 0x48 0xc2) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207d20 : Site 0x207d20 (Form.jcc32 7 0x83) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207d26 : Site 0x207d26 (Form.load64 0x48 0 (.abs (some 7) 3 0x20d120)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207d2e : Site 0x207d2e (Form.lea 0x4c 0 (.base 0 (.d32 0x3000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207d35 : Site 0x207d35 (Form.move 0x4d 0xc1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207d38 : Site 0x207d38 (Form.shr64 0x49 0xe9 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207d3c : Site 0x207d3c (Form.imm64 0x48 0xbf 0xffff800000003000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207d46 : Site 0x207d46 (Form.add64 0x48 0xc7) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207d49 : Site 0x207d49 (Form.test64 0x4d 0xc9) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207d4c : Site 0x207d4c (Form.cmov64 0x49 4 0xf8) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207d50 : Site 0x207d50 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207d5e : Site 0x207d5e (Form.cmp64 0x48 0xd6) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207d61 : Site 0x207d61 (Form.jcc32 3 0x119) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207d80 : Site 0x207d80 (Form.lea 0x4e 1 (.sib 6 (some 8) 0 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207d84 : Site 0x207d84 (Form.shr64 0x49 0xe9 9) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207d92 : Site 0x207d92 (Form.jcc32 5 0xee) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207d98 : Site 0x207d98 (Form.addImm32 0x48 0xc6 0x1000) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207d9f : Site 0x207d9f (Form.cmp64 0x48 0xd6) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207da2 : Site 0x207da2 (Form.jcc 2 0xdc) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207da4 : Site 0x207da4 (Form.jmp32 0xdb) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207da9 : Site 0x207da9 (Form.imm64 0x49 0xb8 0x200000000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207db3 : Site 0x207db3 (Form.load64 0x48 0 (.abs (some 7) 3 0x20d0a0)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207dbb : Site 0x207dbb (Form.move 0x4d 0xc1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207dd6 : Site 0x207dd6 (Form.imm32X 0x41 0xb9 0x4000) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207ddc : Site 0x207ddc (Form.cmov64 0x4c 2 0xc8) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207de0 : Site 0x207de0 (Form.shl64 0x49 0xe1 0x15) :=
  ⟨Form.shl64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.shl64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207de4 : Site 0x207de4 (Form.add64 0x4d 0xc1) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207de7 : Site 0x207de7 (Form.signed32 0x48 0xc0 0xfffffff2) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207dee : Site 0x207dee (Form.cmp64 0x4c 0xc6) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207df1 : Site 0x207df1 (Form.jcc32 2 0x8d) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207df7 : Site 0x207df7 (Form.cmp64 0x49 0xd1) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207dfa : Site 0x207dfa (Form.jcc32 2 0x84) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207e00 : Site 0x207e00 (Form.load64 0x48 7 (.abs (some 7) 3 0x20d120)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207e08 : Site 0x207e08 (Form.lea 0x4c 0 (.base 7 (.d32 0x23000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207e0f : Site 0x207e0f (Form.move 0x4d 0xc1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207e12 : Site 0x207e12 (Form.shr64 0x49 0xe9 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207e16 : Site 0x207e16 (Form.imm64 0x49 0xb9 0xffff800000003000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207e20 : Site 0x207e20 (Form.lea 0x4a 7 (.sib 7 (some 9) 0 (.d32 0x20000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207e28 : Site 0x207e28 (Form.cmov64 0x49 4 0xf8) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207e3b : Site 0x207e3b (Form.cmp64 0x48 0xd6) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207e3e : Site 0x207e3e (Form.jcc 3 0x40) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207e60 : Site 0x207e60 (Form.lea 0x4e 1 (.sib 6 (some 8) 0 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207e64 : Site 0x207e64 (Form.shr64 0x49 0xe9 0x12) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207e72 : Site 0x207e72 (Form.jcc 5 0x10) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207e74 : Site 0x207e74 (Form.addImm32 0x48 0xc6 0x200000) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207e7b : Site 0x207e7b (Form.cmp64 0x48 0xd6) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207e7e : Site 0x207e7e (Form.jcc 2 0xe0) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207e80 : Site 0x207e80 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207e82 : Site 0x207e82 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207e83 : Site 0x207e83 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip207e84 : Site 0x207e84 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207e85 : Site 0x207e85 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip207e86 : Site 0x207e86 (Form.signed32 0x48 0xc0 0xfffffff2) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207e8d : Site 0x207e8d (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207e8e : Site 0x207e8e (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

macro "leaf_enter " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip207d00
   · direct_guard [$args,*]
   direct_step ip207d01
   direct_step ip207d04
   reg_step ip207d07 with [$args,*]
   reg_step ip207d0b with [$args,*]
   direct_jcc32 ip207d0d to 0x207da9 else 0x207d13))

macro "leaf_select " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip207d13 with [$args,*]
   byte_step ip207d1d with [$args,*]
   direct_jcc32 ip207d20 to 0x207da9 else 0x207d26))

macro "leaf_table " "[" args:term,* "]" : tactic => `(tactic|
  (read_step ip207d26 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip207d2e with [$args,*]
   direct_step ip207d35
   reg_step ip207d38 with [$args,*]
   reg_step ip207d3c with [$args,*]
   reg_step ip207d46 with [$args,*]
   reg_step ip207d49 with [$args,*]
   reg_step ip207d4c with [$args,*]
   direct_step ip207d50))

macro "leaf_test_small " "[" args:term,* "]" : tactic => `(tactic|
  (byte_step ip207d5e with [$args,*]
   direct_jcc32 ip207d61 to 0x207e80 else 0x207d67))

macro "leaf_small_address " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip207d80 with [$args,*]
   reg_step ip207d84 with [$args,*]))

macro "leaf_small_jump " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_jcc32 ip207d92 to 0x207e86 else 0x207d98))

macro "leaf_small_next " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip207d98 with [$args,*]
   byte_step ip207d9f with [$args,*]
   direct_jcc ip207da2 to 0x207d80 else 0x207da4))

macro "leaf_small_out " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_jump ip207da4 to 0x207e84))

macro "leaf_large_base " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip207da9 with [$args,*]
   read_step ip207db3 with [$args,*]
   · direct_guard [$args,*]
   direct_step ip207dbb))

macro "leaf_large_size " "[" args:term,* "]" : tactic => `(tactic|
  (extra_step ip207dd6 with [$args,*]
   reg_step ip207ddc with [$args,*]
   wide_step ip207de0
   reg_step ip207de4 with [$args,*]))

macro "leaf_large_below " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip207de7 with [$args,*]
   byte_step ip207dee with [$args,*]
   direct_jcc32 ip207df1 to 0x207e84 else 0x207df7))

macro "leaf_large_above " "[" args:term,* "]" : tactic => `(tactic|
  (byte_step ip207df7 with [$args,*]
   direct_jcc32 ip207dfa to 0x207e84 else 0x207e00))

macro "leaf_large_table " "[" args:term,* "]" : tactic => `(tactic|
  (read_step ip207e00 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip207e08 with [$args,*]
   direct_step ip207e0f
   reg_step ip207e12 with [$args,*]
   reg_step ip207e16 with [$args,*]
   reg_step ip207e20 with [$args,*]
   reg_step ip207e28 with [$args,*]))

macro "leaf_test_large " "[" args:term,* "]" : tactic => `(tactic|
  (byte_step ip207e3b with [$args,*]
   direct_jcc ip207e3e to 0x207e80 else 0x207e40))

macro "leaf_large_address " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip207e60 with [$args,*]
   reg_step ip207e64 with [$args,*]))

macro "leaf_large_jump " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_jcc ip207e72 to 0x207e84 else 0x207e74))

macro "leaf_large_next " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip207e74 with [$args,*]
   byte_step ip207e7b with [$args,*]
   direct_jcc ip207e7e to 0x207e60 else 0x207e80))

end Kernel.Proofs.Direct.UserCopy
