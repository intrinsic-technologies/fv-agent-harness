import Kernel.Proofs.Guard

namespace Kernel.Proofs.Direct.RandomRun
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip206c96 : Site 0x206c96 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206c98 : Site 0x206c98 (Form.nop [] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ca0 : Site 0x206ca0 (Form.load32 1 (.sib 5 (some 0) 0 (.d8 0x90))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ca4 : Site 0x206ca4 (Form.store32 1 (.base 0 (.d32 0x629940))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206caa : Site 0x206caa (Form.add8 0x48 0xc0 4) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206cae : Site 0x206cae (Form.compare8 0x48 0xf8 0x20) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206cb2 : Site 0x206cb2 (Form.jcc 5 0xec) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206cb4 : Site 0x206cb4 (Form.storeImm 0x48 (.rip 0x422ca1) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

macro "random_key_start " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_step ip206c96
   direct_step ip206c98))

macro "random_key_reset " "[" args:term,* "]" : tactic => `(tactic|
  (refine Cert.storeRip ip206cb4 0x629960 0x206cbf 0 (by decide +kernel) (by decide) (by decide +kernel) rfl ?_ ?_
   · direct_guard [$args,*]))

end Kernel.Proofs.Direct.RandomRun
