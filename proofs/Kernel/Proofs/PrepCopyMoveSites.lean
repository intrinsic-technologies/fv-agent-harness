import Kernel.Proofs.PrepCopyExtra

namespace Kernel.Proofs.Direct.PrepCopy.Bus
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip206e90 : Site 0x206e90 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206e91 : Site 0x206e91 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206e94 : Site 0x206e94 (Form.move 0x48 0xf8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206e97 : Site 0x206e97 (Form.cmp64 0x48 0xf7) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206e9a : Site 0x206e9a (Form.jcc 3 0x26) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206e9c : Site 0x206e9c (Form.test64 0x48 0xd2) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206e9f : Site 0x206e9f (Form.jcc 4 0x41) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ea1 : Site 0x206ea1 (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ea3 : Site 0x206ea3 (Form.nop [0x66,0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206eb0 : Site 0x206eb0 (Form.read8 7 (.sib 6 (some 1) 0 .none)) :=
  ⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.read8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206eb4 : Site 0x206eb4 (Form.store8X 0x40 7 (.sib 0 (some 1) 0 .none)) :=
  ⟨Form.store8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206eb8 : Site 0x206eb8 (Form.inc64 0x48 0xc1) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206ebb : Site 0x206ebb (Form.cmp64 0x48 0xca) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206ebe : Site 0x206ebe (Form.jcc 5 0xf0) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ec0 : Site 0x206ec0 (Form.jmp8 0x20) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ec2 : Site 0x206ec2 (Form.test64 0x48 0xd2) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206ec5 : Site 0x206ec5 (Form.jcc 4 0x1b) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ec7 : Site 0x206ec7 (Form.move 0x48 0xd1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206eca : Site 0x206eca (Form.nop [0x66] (.sib 0 (some 0) 0 (.d8 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ed0 : Site 0x206ed0 (Form.read8 7 (.sib 6 (some 2) 0 (.d8 0xff))) :=
  ⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.read8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ed5 : Site 0x206ed5 (Form.store8X 0x40 7 (.sib 0 (some 2) 0 (.d8 0xff))) :=
  ⟨Form.store8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206eda : Site 0x206eda (Form.dec64 0x48 0xc9) :=
  ⟨Form.dec64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.dec64_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206edd : Site 0x206edd (Form.move 0x48 0xca) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ee0 : Site 0x206ee0 (Form.jcc 5 0xee) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ee2 : Site 0x206ee2 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ee3 : Site 0x206ee3 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.PrepCopy.Bus
