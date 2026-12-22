import Kernel.Proofs.DirectExtra

namespace Kernel.Proofs.Direct.UserImage
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip20bb72 : Site 0x20bb72 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bb73 : Site 0x20bb73 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bb76 : Site 0x20bb76 (Form.pushX 0x41 0x57) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bb78 : Site 0x20bb78 (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bb7a : Site 0x20bb7a (Form.pushX 0x41 0x55) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bb7c : Site 0x20bb7c (Form.pushX 0x41 0x54) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bb7e : Site 0x20bb7e (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bb7f : Site 0x20bb7f (Form.subImm8 0x48 0xec 0x28) :=
  ⟨Form.subImm8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bb83 : Site 0x20bb83 (Form.move32 0xf2) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bb85 : Site 0x20bb85 (Form.load64 0x48 6 (.abs (some 2) 3 0x20d0a0)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bb8d : Site 0x20bb8d (Form.cmpImm32 0x48 0xfe 0x4000001) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bb94 : Site 0x20bb94 (Form.jcc 3 5) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bb9b : Site 0x20bb9b (Form.addImm32 0x48 0xc6 0xfc000000) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bba2 : Site 0x20bba2 (Form.shr64 0x48 0xee 0x15) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bba6 : Site 0x20bba6 (Form.cmpImm32 0x48 0xfe 0x4000) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bbad : Site 0x20bbad (Form.imm32X 0x41 0xbe 0x4000) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bbb3 : Site 0x20bbb3 (Form.cmov64 0x4c 2 0xf6) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bbb7 : Site 0x20bbb7 (Form.imm64 0x48 0xbf 0xffff800000003000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bbc1 : Site 0x20bbc1 (Form.load64 0x4c 4 (.abs (some 2) 3 0x20d120)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bbc9 : Site 0x20bbc9 (Form.lea 0x49 2 (.sib 12 none 0 (.d32 0x23000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bbd1 : Site 0x20bbd1 (Form.move 0x48 0xd6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bbd4 : Site 0x20bbd4 (Form.shr64 0x48 0xee 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bbd8 : Site 0x20bbd8 (Form.lea 0x49 6 (.sib 12 (some 7) 0 (.d32 0x20000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bbe0 : Site 0x20bbe0 (Form.cmov64 0x48 4 0xf2) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bbe4 : Site 0x20bbe4 (Form.cmp64 0x4c 0xf1) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bbe7 : Site 0x20bbe7 (Form.jcc 3 0x19) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bbe9 : Site 0x20bbe9 (Form.nop [] (.base 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bbf4 : Site 0x20bbf4 (Form.jcc32 5 0x187) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bbfa : Site 0x20bbfa (Form.inc64 0x48 0xc1) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bbfd : Site 0x20bbfd (Form.cmp64 0x49 0xce) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bc00 : Site 0x20bc00 (Form.jcc 5 0xee) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

macro "image_save " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip20bb72
   · direct_guard [$args,*]
   direct_step ip20bb73
   reg_step ip20bb76 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip20bb78 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip20bb7a with [$args,*]
   · direct_guard [$args,*]
   reg_step ip20bb7c with [$args,*]
   · direct_guard [$args,*]
   direct_step ip20bb7e
   · direct_guard [$args,*]
   extra_step ip20bb7f with [$args,*]))

macro "image_src_enter " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip20bb83 with [$args,*]
   read_step ip20bb85 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip20bb8d with [$args,*]
   direct_jcc ip20bb94 to 0x20bb9b else 0x20bb96))

macro "image_src_limit " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip20bb9b with [$args,*]
   reg_step ip20bba2 with [$args,*]
   reg_step ip20bba6 with [$args,*]
   extra_step ip20bbad with [$args,*]
   reg_step ip20bbb3 with [$args,*]))

macro "image_src_huge " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip20bbb7 with [$args,*]
   read_step ip20bbc1 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip20bbc9 with [$args,*]
   direct_step ip20bbd1
   reg_step ip20bbd4 with [$args,*]
   reg_step ip20bbd8 with [$args,*]
   reg_step ip20bbe0 with [$args,*]))

macro "image_scan_test " "[" args:term,* "]" : tactic => `(tactic|
  (byte_step ip20bbe4 with [$args,*]
   direct_jcc ip20bbe7 to 0x20bc02 else 0x20bbe9))

macro "image_scan_pad " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_step ip20bbe9))

macro "image_scan_taken " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_jcc32 ip20bbf4 to 0x20bd81 else 0x20bbfa))

macro "image_scan_tail " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip20bbfa with [$args,*]
   byte_step ip20bbfd with [$args,*]
   direct_jcc ip20bc00 to 0x20bbf0 else 0x20bc02))

end Kernel.Proofs.Direct.UserImage
