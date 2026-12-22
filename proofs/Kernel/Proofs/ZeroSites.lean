import Kernel.Proofs.DirectRegs

namespace Kernel.Proofs.Direct.ZeroPage
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip206f40 : Site 0x206f40 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206f41 : Site 0x206f41 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206f44 : Site 0x206f44 (Form.move 0x48 0xf9) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206f47 : Site 0x206f47 (Form.shr64 0x48 0xe9 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206f4b : Site 0x206f4b (Form.imm64 0x48 0xb8 0xffff800000000000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206f55 : Site 0x206f55 (Form.add64 0x48 0xf8) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206f58 : Site 0x206f58 (Form.test64 0x48 0xc9) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206f5b : Site 0x206f5b (Form.cmov64 0x48 4 0xc7) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206f5f : Site 0x206f5f (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206f61 : Site 0x206f61 (Form.nop [0x66,0x66,0x66,0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206f70 : Site 0x206f70 (Form.storeImm 0x48 (.sib 0 (some 1) 3 .none) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206f78 : Site 0x206f78 (Form.inc64 0x48 0xc1) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206f7b : Site 0x206f7b (Form.cmpImm32 0x48 0xf9 0x200) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206f82 : Site 0x206f82 (Form.jcc 5 0xec) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206f84 : Site 0x206f84 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206f85 : Site 0x206f85 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

macro "zero_entry " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip206f40
   · direct_guard [$args,*]
   direct_step ip206f41
   direct_step ip206f44
   reg_step ip206f47 with [$args,*]
   reg_step ip206f4b with [$args,*]
   reg_step ip206f55 with [$args,*]
   reg_step ip206f58 with [$args,*]
   reg_step ip206f5b with [$args,*]
   direct_step ip206f5f
   direct_step ip206f61))

end Kernel.Proofs.Direct.ZeroPage
