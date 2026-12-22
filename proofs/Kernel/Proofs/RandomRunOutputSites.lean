import Kernel.Proofs.DirectRegs

namespace Kernel.Proofs.Direct.RandomRun
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip206b90 : Site 0x206b90 (Form.load32 1 (.sib 5 (some 0) 2 (.d32 0xffffff30))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206b9b : Site 0x206b9b (Form.store32 1 (.sib 2 (some 0) 2 .none)) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206b9e : Site 0x206b9e (Form.inc64 0x48 0xc0) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206ba1 : Site 0x206ba1 (Form.compare8 0x48 0xf8 0x10) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ba5 : Site 0x206ba5 (Form.jcc 5 0xe9) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ba7 : Site 0x206ba7 (Form.addImm32 0x48 0xc4 0xa8) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

macro "random_output_pop " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip206ba7 with [$args,*]))

end Kernel.Proofs.Direct.RandomRun
