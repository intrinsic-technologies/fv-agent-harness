import Kernel.Proofs.DirectWide

namespace Kernel.Proofs.Direct.RandomRun
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip206999 : Site 0x206999 (Form.imm32 0xb8 0xa) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20699e : Site 0x20699e (Form.load32 2 (.base 5 (.d8 0xac))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2069a1 : Site 0x2069a1 (Form.nop [0x66,0x66,0x66,0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2069b0 : Site 0x2069b0 (Form.store32 0 (.base 5 (.d32 0xffffff7c))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206b11 : Site 0x206b11 (Form.load32 0 (.base 5 (.d32 0xffffff7c))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206b78 : Site 0x206b78 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206b7a : Site 0x206b7a (Form.load64 0x48 2 (.base 5 (.d32 0xffffff70))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206b81 : Site 0x206b81 (Form.nop [0x66,0x66,0x66,0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

macro "random_round_init " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip206999
   direct_step ip20699e
   · direct_guard [$args,*]
   direct_step ip2069a1))

macro "random_round_save " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2069b0
   · direct_guard [$args,*]))

macro "random_round_reload " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip206b11
   · direct_guard [$args,*]))

macro "random_round_done " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip206b78
   read_step ip206b7a with [$args,*]
   · direct_guard [$args,*]
   direct_step ip206b81))

end Kernel.Proofs.Direct.RandomRun
