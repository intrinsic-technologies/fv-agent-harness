import Kernel.Proofs.DirectBytes

namespace Kernel.Proofs.Direct.Fill
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip206ef0 : Site 0x206ef0 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ef1 : Site 0x206ef1 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ef4 : Site 0x206ef4 (Form.move 0x48 0xf8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ef7 : Site 0x206ef7 (Form.test64 0x48 0xd2) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206efa : Site 0x206efa (Form.jcc 4 0x10) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206efc : Site 0x206efc (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206efe : Site 0x206efe (Form.nop2) :=
  ⟨Form.nop2_ok, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206f00 : Site 0x206f00 (Form.store8X 0x40 6 (.sib 0 (some 1) 0 .none)) :=
  ⟨Form.store8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206f04 : Site 0x206f04 (Form.inc64 0x48 0xc1) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206f07 : Site 0x206f07 (Form.cmp64 0x48 0xca) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206f0a : Site 0x206f0a (Form.jcc 5 0xf4) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206f0c : Site 0x206f0c (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206f0d : Site 0x206f0d (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

macro "fill_entry " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip206ef0
   · direct_guard [$args,*]
   direct_step ip206ef1
   direct_step ip206ef4
   reg_step ip206ef7 with [$args,*]
   direct_jcc ip206efa to 0x206f0c else 0x206efc))

macro "fill_start " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip206efc
   byte_step ip206efe with [$args,*]))

macro "fill_cycle " "[" args:term,* "]" : tactic => `(tactic|
  (byte_step ip206f00 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip206f04 with [$args,*]
   byte_step ip206f07 with [$args,*]
   direct_jcc ip206f0a to 0x206f00 else 0x206f0c))

end Kernel.Proofs.Direct.Fill
