import Kernel.Proofs.DirectExtra

import Kernel.Proofs.UserMapRunMul32

namespace Kernel.Proofs.Direct.UserAlloc
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip20ba90 : Site 0x20ba90 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20ba91 : Site 0x20ba91 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20ba94 : Site 0x20ba94 (Form.pushX 0x41 0x57) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20ba96 : Site 0x20ba96 (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20ba98 : Site 0x20ba98 (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20ba99 : Site 0x20ba99 (Form.push 0x50) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20ba9a : Site 0x20ba9a (Form.move 0x48 0xf0) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20ba9d : Site 0x20ba9d (Form.shr64 0x48 0xe8 0x1a) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20baa1 : Site 0x20baa1 (Form.compare8 0x48 0xf8 0x40) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20baa5 : Site 0x20baa5 (Form.jcc 5 0x27) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20baa7 : Site 0x20baa7 (Form.imm64 0x48 0xb8 0x104000000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bab1 : Site 0x20bab1 (UserMap.sub64 0x48 0xf0) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bab4 : Site 0x20bab4 (Form.cmp64 0x48 0xd0) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bab7 : Site 0x20bab7 (Form.jcc 2 0x15) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bab9 : Site 0x20bab9 (Form.addImm32 0x48 0xc2 0xfff) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bac7 : Site 0x20bac7 (Form.call 0xffff9a54) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bacc : Site 0x20bacc (Form.jmp8 0x61) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bace : Site 0x20bace (Form.move 0x49 0xd6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bad1 : Site 0x20bad1 (Form.move 0x48 0xfb) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bad4 : Site 0x20bad4 (Form.move 0x49 0xf7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bad7 : Site 0x20bad7 (Form.call 0xffffbd54) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20badc : Site 0x20badc (Form.move 0x48 0xc1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20badf : Site 0x20badf (Form.move 0x4c 0xf8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bae2 : Site 0x20bae2 (Form.shr64 0x48 0xe8 0x21) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bae6 : Site 0x20bae6 (Form.signed32 0x48 0xc0 0xffffffea) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20baed : Site 0x20baed (Form.jcc 4 0x42) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bb2f : Site 0x20bb2f (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bb31 : Site 0x20bb31 (Form.add8 0x48 0xc4 8) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bb35 : Site 0x20bb35 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bb36 : Site 0x20bb36 (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bb38 : Site 0x20bb38 (Form.popX 0x41 0x5f) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bb3a : Site 0x20bb3a (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bb3b : Site 0x20bb3b (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

macro "alloc_unmap_enter " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip20ba90
   · direct_guard [$args,*]
   direct_step ip20ba91
   reg_step ip20ba94 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip20ba96 with [$args,*]
   · direct_guard [$args,*]
   direct_step ip20ba98
   · direct_guard [$args,*]
   direct_step ip20ba99
   · direct_guard [$args,*]
   direct_step ip20ba9a
   reg_step ip20ba9d with [$args,*]
   direct_step ip20baa1
   direct_jcc ip20baa5 to 0x20bace else 0x20baa7))

macro "alloc_unmap_room " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip20baa7 with [$args,*]
   reg_step ip20bab1 with [$args,*]
   byte_step ip20bab4 with [$args,*]
   direct_jcc ip20bab7 to 0x20bace else 0x20bab9))

macro "alloc_unmap_high " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip20badc
   direct_step ip20badf
   reg_step ip20bae2 with [$args,*]
   reg_step ip20bae6 with [$args,*]
   direct_jcc ip20baed to 0x20bb31 else 0x20baef))

end Kernel.Proofs.Direct.UserAlloc
