import Kernel.Proofs.DirectRegs

import Kernel.Proofs.UserMapRunMul32

namespace Kernel.Proofs.Direct.UserAlloc
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip207830 : Site 0x207830 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207831 : Site 0x207831 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207834 : Site 0x207834 (Form.imm32 0xb8 0x20d210) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207839 : Site 0x207839 (UserMap.sub64 0x48 0xc7) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20783c : Site 0x20783c (Form.shr64 0x48 0xef 4) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207840 : Site 0x207840 (UserMap.imul32Imm32 0xc7 0xb823ee09) :=
  ⟨UserMap.imul32Imm32_ok _ _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207846 : Site 0x207846 (Form.load64 0x48 1 (.abs (some 0) 3 0x20d0a0)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20784e : Site 0x20784e (Form.cmpImm32 0x48 0xf9 0x4000001) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207855 : Site 0x207855 (Form.jcc 3 4) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20785b : Site 0x20785b (Form.addImm32 0x48 0xc1 0xfc000000) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207862 : Site 0x207862 (Form.shr64 0x48 0xe9 0x15) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207866 : Site 0x207866 (Form.cmpImm32 0x48 0xf9 0x4000) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20786d : Site 0x20786d (Form.imm32 0xb8 0x4000) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207872 : Site 0x207872 (Form.cmov64 0x48 2 0xc1) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207876 : Site 0x207876 (Form.shl64 0x48 0xe0 0x15) :=
  ⟨Form.shl64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.shl64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20787a : Site 0x20787a (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20787b : Site 0x20787b (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.UserAlloc
