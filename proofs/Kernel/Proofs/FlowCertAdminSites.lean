import Kernel.Proofs.DirectBytes

namespace Kernel.Proofs.Direct.FlowCert
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip209de0 : Site 0x209de0 (Form.load32 2 (.sib 7 (some 1) 2 .none)) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209de6 : Site 0x209de6 (Form.inc64 0x48 0xc1) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209de9 : Site 0x209de9 (Form.compare8 0x48 0xf9 0x10) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209ded : Site 0x209ded (Form.jcc 5 0xf1) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209fb7 : Site 0x209fb7 (Form.inc64 0x48 0xc1) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209fba : Site 0x209fba (Form.cmpImm32 0x48 0xf9 0x80) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209fc1 : Site 0x209fc1 (Form.jcc 5 0xed) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.FlowCert
