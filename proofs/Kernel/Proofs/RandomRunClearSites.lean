import Kernel.Proofs.DirectRegs

namespace Kernel.Proofs.Direct.RandomRun
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip206cbf : Site 0x206cbf (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206cc1 : Site 0x206cc1 (Form.load64 0x48 6 (.base 5 (.d8 0xd0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206cc5 : Site 0x206cc5 (Form.nop [0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206cd8 : Site 0x206cd8 (Form.inc64 0x48 0xc0) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206cdb : Site 0x206cdb (Form.compare8 0x48 0xf8 0x10) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206cdf : Site 0x206cdf (Form.jcc 5 0xef) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ce1 : Site 0x206ce1 (Form.imm32 0xba 0x629980) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ce6 : Site 0x206ce6 (Form.move 0x4c 0xff) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ce9 : Site 0x206ce9 (Form.move 0x48 0xd9) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206cec : Site 0x206cec (Form.call 0xffffee9f) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206cf1 : Site 0x206cf1 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206cf4 : Site 0x206cf4 (Form.signed32 0x48 0xc0 0xfffffff2) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206cfb : Site 0x206cfb (Form.cmov64 0x48 4 0xc3) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206cff : Site 0x206cff (Form.add8 0x48 0xc4 0x48) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

macro "random_clear_init " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip206cbf
   read_step ip206cc1 with [$args,*]
   · direct_guard [$args,*]
   direct_step ip206cc5))

macro "random_clear_next " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip206cd8 with [$args,*]
   direct_step ip206cdb
   direct_jcc ip206cdf to 0x206cd0 else 0x206ce1))

macro "random_user_copy " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip206ce1
   direct_step ip206ce6
   direct_step ip206ce9
   direct_call ip206cec to 0x205b90 return 0x206cf1
   · direct_guard [$args,*]))

macro "random_user_result " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip206cf1 with [$args,*]
   reg_step ip206cf4 with [$args,*]
   reg_step ip206cfb with [$args,*]))

macro "random_leave " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_step ip206cff))

end Kernel.Proofs.Direct.RandomRun
