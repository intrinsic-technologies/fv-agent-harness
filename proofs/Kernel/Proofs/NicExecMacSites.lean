import Kernel.Proofs.DirectBytes
import Kernel.Proofs.ColdGuardSlotRules
import Kernel.Proofs.ReadFamily
import Kernel.Proofs.GprFamily

namespace Kernel.Proofs.Direct.NicExec.MacCompare
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip206f10 : Site 0x206f10 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206f11 : Site 0x206f11 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206f14 : Site 0x206f14 (Form.test64 0x48 0xd2) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206f17 : Site 0x206f17 (Form.jcc 4 0x1d) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206f19 : Site 0x206f19 (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206f1b : Site 0x206f1b (Form.nop [] (.sib 0 (some 0) 0 (.d8 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206f20 : Site 0x206f20 (Form.read8 0 (.sib 7 (some 1) 0 .none)) :=
  ⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.read8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206f24 : Site 0x206f24 (Form.read8X 0x44 0 (.sib 6 (some 1) 0 .none)) :=
  ⟨Form.read8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.read8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206f2c : Site 0x206f2c (Form.jcc 5 0xc) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206f2e : Site 0x206f2e (Form.inc64 0x48 0xc1) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206f31 : Site 0x206f31 (Form.cmp64 0x48 0xca) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206f34 : Site 0x206f34 (Form.jcc 5 0xea) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206f36 : Site 0x206f36 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206f38 : Site 0x206f38 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206f39 : Site 0x206f39 Form.ret :=
  ⟨Form.ret_ok,Form.ret_local,by decide +kernel,by intro s t; rfl⟩

macro "guard_flow_206f19 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip206f19 with [$args,*]
   guard_step ip206f1b with [$args,*]))

macro "guard_flow_206f36 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip206f36 with [$args,*]
   guard_step ip206f38 with [$args,*]
   · direct_guard [$args,*]))

end Kernel.Proofs.Direct.NicExec.MacCompare
