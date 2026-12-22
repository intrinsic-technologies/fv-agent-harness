import Kernel.Proofs.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem ip20747c : Site 0x20747c (Form.push 0x50) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip20747d : Site 0x20747d (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip20747e : Site 0x20747e (Form.push 0x51) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip20747f : Site 0x20747f (Form.push 0x52) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip207480 : Site 0x207480 (Form.push 0x56) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip207481 : Site 0x207481 (Form.push 0x57) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip207482 : Site 0x207482 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip207483 : Site 0x207483 (Form.pushX 0x41 0x50) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.pushX_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip207485 : Site 0x207485 (Form.pushX 0x41 0x51) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.pushX_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip207487 : Site 0x207487 (Form.pushX 0x41 0x52) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.pushX_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip207489 : Site 0x207489 (Form.pushX 0x41 0x53) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.pushX_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip20748b : Site 0x20748b (Form.pushX 0x41 0x54) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.pushX_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip20748d : Site 0x20748d (Form.pushX 0x41 0x55) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.pushX_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip20748f : Site 0x20748f (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.pushX_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip207491 : Site 0x207491 (Form.pushX 0x41 0x57) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.pushX_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip207493 : Site 0x207493 (Form.move 0x48 0xe7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip207496 : Site 0x207496 (Form.call 0xffff9865) :=
  ⟨Form.call_ok _, Form.call_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip20749b : Site 0x20749b (Form.jmp32 0xfffffc17) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _,
    by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.TrapLanding
