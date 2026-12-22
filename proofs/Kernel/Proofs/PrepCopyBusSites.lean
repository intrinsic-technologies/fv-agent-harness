import Kernel.Proofs.DirectBytes

namespace Kernel.Proofs.Direct.PrepCopy.Bus
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip206e60 : Site 0x206e60 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206e61 : Site 0x206e61 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206e64 : Site 0x206e64 (Form.move 0x48 0xf8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206e67 : Site 0x206e67 (Form.test64 0x48 0xd2) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206e6a : Site 0x206e6a (Form.jcc 4 0x14) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206e6c : Site 0x206e6c (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206e6e : Site 0x206e6e (Form.nop2) :=
  ⟨Form.nop2_ok, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206e70 : Site 0x206e70 (Form.read8 7 (.sib 6 (some 1) 0 .none)) :=
  ⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.read8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206e74 : Site 0x206e74 (Form.store8X 0x40 7 (.sib 0 (some 1) 0 .none)) :=
  ⟨Form.store8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206e78 : Site 0x206e78 (Form.inc64 0x48 0xc1) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206e7b : Site 0x206e7b (Form.cmp64 0x48 0xca) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206e7e : Site 0x206e7e (Form.jcc 5 0xf0) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206e80 : Site 0x206e80 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206e81 : Site 0x206e81 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

macro "copy_entry " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip206e60
   · direct_guard [$args,*]
   direct_step ip206e61
   direct_step ip206e64
   reg_step ip206e67 with [$args,*]
   direct_jcc ip206e6a to 0x206e80 else 0x206e6c))

macro "copy_start " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip206e6c
   byte_step ip206e6e with [$args,*]))

end Kernel.Proofs.Direct.PrepCopy.Bus
