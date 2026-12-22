import Kernel.Proofs.SysTransitionForms

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem ip207070 : Site 0x207070 (Form.store64 0x48 4 (.rip 0x423909)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207077 : Site 0x207077 (Form.signed32 0x48 0xc4 0x1240000) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20707e : Site 0x20707e (Form.pushImm8 0x23) :=
  ⟨Form.pushImm8_ok _, Form.pushImm8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207080 : Site 0x207080 (Form.pushRip 0x4238fa) :=
  ⟨Form.pushRip_ok _, Form.pushRip_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207086 : Site 0x207086 (Form.pushX 0x41 0x53) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207088 : Site 0x207088 (Form.pushImm8 0x2b) :=
  ⟨Form.pushImm8_ok _, Form.pushImm8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20708a : Site 0x20708a (Form.push 0x51) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20708b : Site 0x20708b (Form.pushImm8 0) :=
  ⟨Form.pushImm8_ok _, Form.pushImm8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20708d : Site 0x20708d (Form.pushImm32 0x100) :=
  ⟨Form.pushImm32_ok _, Form.pushImm32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207092 : Site 0x207092 (Form.push 0x50) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207093 : Site 0x207093 (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207094 : Site 0x207094 (Form.push 0x51) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207095 : Site 0x207095 (Form.push 0x52) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207096 : Site 0x207096 (Form.push 0x56) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207097 : Site 0x207097 (Form.push 0x57) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207098 : Site 0x207098 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207099 : Site 0x207099 (Form.pushX 0x41 0x50) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20709b : Site 0x20709b (Form.pushX 0x41 0x51) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20709d : Site 0x20709d (Form.pushX 0x41 0x52) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20709f : Site 0x20709f (Form.pushX 0x41 0x53) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2070a1 : Site 0x2070a1 (Form.pushX 0x41 0x54) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2070a3 : Site 0x2070a3 (Form.pushX 0x41 0x55) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2070a5 : Site 0x2070a5 (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2070a7 : Site 0x2070a7 (Form.pushX 0x41 0x57) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2070a9 : Site 0x2070a9 (Form.cld) :=
  ⟨Form.cld_ok, Form.cld_local, by decide +kernel, by intro s t; rfl⟩

theorem ip2070aa : Site 0x2070aa (Form.move 0x48 0xe7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2070ad : Site 0x2070ad (Form.call 0xffff9bbe) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2070b2 : Site 0x2070b2 (Form.jmp32 0) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
