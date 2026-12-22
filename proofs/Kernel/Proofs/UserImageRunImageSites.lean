import Kernel.Proofs.DirectRegs

namespace Kernel.Proofs.Direct.UserImage
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip205760 : Site 0x205760 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip205761 : Site 0x205761 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205764 : Site 0x205764 (Form.pushX 0x41 0x57) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205766 : Site 0x205766 (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205768 : Site 0x205768 (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip205769 : Site 0x205769 (Form.push 0x50) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20576a : Site 0x20576a (Form.move 0x48 0xf8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20576d : Site 0x20576d (Form.imm32 0xb9 0x20d210) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205772 : Site 0x205772 (Form.move 0x48 0xfa) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20577c : Site 0x20577c (Form.imm64 0x48 0xbf 0x823ee08fb823ee09) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20578a : Site 0x20578a (Form.load64 0x48 2 (.base 6 (.d32 0x2f8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205791 : Site 0x205791 (Form.shl64 0x48 0xe2 0xc) :=
  ⟨Form.shl64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.shl64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205798 : Site 0x205798 (Form.signed32 0x48 0xc3 0xfffffff4) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2057a7 : Site 0x2057a7 (Form.jcc 7 0x30) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2057a9 : Site 0x2057a9 (Form.move 0x49 0xc6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2057ac : Site 0x2057ac (Form.move 0x49 0xf7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2057af : Site 0x2057af (Form.move 0x48 0xf0) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2057b5 : Site 0x2057b5 (Form.shr64 0x48 0xe8 4) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2057bf : Site 0x2057bf (Form.call 0x637c) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2057c4 : Site 0x2057c4 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2057c7 : Site 0x2057c7 (Form.jcc 5 0x10) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2057c9 : Site 0x2057c9 (Form.load64 0x49 0 (.base 15 (.d32 0x2f8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2057d0 : Site 0x2057d0 (Form.store64 0x49 0 (.base 14 (.d32 0x2f8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2057d7 : Site 0x2057d7 (Form.xor32 0xdb) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2057d9 : Site 0x2057d9 (Form.move 0x48 0xd8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2057dc : Site 0x2057dc (Form.add8 0x48 0xc4 8) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2057e0 : Site 0x2057e0 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2057e1 : Site 0x2057e1 (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2057e3 : Site 0x2057e3 (Form.popX 0x41 0x5f) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2057e5 : Site 0x2057e5 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2057e6 : Site 0x2057e6 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

macro "image_wrapper_push " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip205760
   · direct_guard [$args,*]
   direct_step ip205761
   reg_step ip205764 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip205766 with [$args,*]
   · direct_guard [$args,*]
   direct_step ip205768
   · direct_guard [$args,*]
   direct_step ip205769
   · direct_guard [$args,*]))

macro "image_wrapper_ptr " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_step ip20576a
   direct_step ip20576d
   direct_step ip205772))

macro "image_wrapper_const " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip20577c with [$args,*]))

macro "image_wrapper_read " "[" args:term,* "]" : tactic => `(tactic|
  (read_step ip20578a with [$args,*]
   · direct_guard [$args,*]
   wide_step ip205791))

macro "image_wrapper_err " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip205798 with [$args,*]))

macro "image_wrapper_branch " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_jcc ip2057a7 to 0x2057d9 else 0x2057a9))

macro "image_wrapper_args " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_step ip2057a9
   direct_step ip2057ac
   direct_step ip2057af))

macro "image_wrapper_shr " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip2057b5 with [$args,*]))

macro "image_wrapper_call " "[" args:term,* "]" : tactic => `(tactic|
  (direct_call ip2057bf to 0x20bb40 return 0x2057c4
   · direct_guard [$args,*]))

macro "image_wrapper_result " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip2057c4 with [$args,*]
   direct_jcc ip2057c7 to 0x2057d9 else 0x2057c9))

macro "image_wrapper_count " "[" args:term,* "]" : tactic => `(tactic|
  (read_step ip2057c9 with [$args,*]
   · direct_guard [$args,*]
   wide_step ip2057d0
   · direct_guard [$args,*]
   direct_step ip2057d7))

macro "image_wrapper_pop " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2057d9
   direct_step ip2057dc
   direct_step ip2057e0
   · direct_guard [$args,*]
   reg_step ip2057e1 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip2057e3 with [$args,*]
   · direct_guard [$args,*]
   direct_step ip2057e5
   · direct_guard [$args,*]
   direct_return ip2057e6 to 0x201497 with [$args,*]))

end Kernel.Proofs.Direct.UserImage
