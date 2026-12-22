import Kernel.Proofs.IngressRunSource

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter
open X86 X86.Machine X86Proofs
open Direct.IngressFilter (LoadAt read8_ok read16_ok read8X_ok read16X_ok)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip206533 : LoadAt 0x206533 [0x0f,0xb6,0x06] 3 8 0 (.base 6 .none) :=
  ⟨fun p => read8_ok p 0 (.base 6 .none)
    (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel⟩

theorem ip206556 : LoadAt 0x206556 [0x44,0x0f,0xb6,0x44,0x06,0x02] 6 8 8 (.sib 6 (some 0) 0 (.d8 0x02)) :=
  ⟨fun p => read8X_ok p 0x44 0 (.sib 6 (some 0) 0 (.d8 0x02))
    (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel⟩

theorem ip206574 : LoadAt 0x206574 [0x0f,0xb6,0x46,0x06] 4 8 0 (.base 6 (.d8 0x06)) :=
  ⟨fun p => read8_ok p 0 (.base 6 (.d8 0x06))
    (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel⟩

theorem ip206596 : LoadAt 0x206596 [0x44,0x0f,0xb6,0x44,0x06,0x07] 6 8 8 (.sib 6 (some 0) 0 (.d8 0x07)) :=
  ⟨fun p => read8X_ok p 0x44 0 (.sib 6 (some 0) 0 (.d8 0x07))
    (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel⟩

theorem ip2065b7 : LoadAt 0x2065b7 [0x0f,0xb7,0x46,0x0c] 4 16 0 (.base 6 (.d8 0x0c)) :=
  ⟨fun p => read16_ok p 0 (.base 6 (.d8 0x0c))
    (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel⟩

theorem ip2065d7 : LoadAt 0x2065d7 [0x0f,0xb7,0x4e,0x10] 4 16 1 (.base 6 (.d8 0x10)) :=
  ⟨fun p => read16_ok p 1 (.base 6 (.d8 0x10))
    (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel⟩

theorem ip2065fb : LoadAt 0x2065fb [0x0f,0xb6,0x46,0x14] 4 8 0 (.base 6 (.d8 0x14)) :=
  ⟨fun p => read8_ok p 0 (.base 6 (.d8 0x14))
    (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel⟩

theorem ip2065ff : LoadAt 0x2065ff [0x0f,0xb6,0x56,0x15] 4 8 2 (.base 6 (.d8 0x15)) :=
  ⟨fun p => read8_ok p 2 (.base 6 (.d8 0x15))
    (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel⟩

theorem ip20661c : LoadAt 0x20661c [0x0f,0xb6,0x56,0x1a] 4 8 2 (.base 6 (.d8 0x1a)) :=
  ⟨fun p => read8_ok p 2 (.base 6 (.d8 0x1a))
    (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel⟩

theorem ip206625 : LoadAt 0x206625 [0x44,0x0f,0xb6,0x4e,0x1b] 5 8 9 (.base 6 (.d8 0x1b)) :=
  ⟨fun p => read8X_ok p 0x44 1 (.base 6 (.d8 0x1b))
    (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel⟩

theorem ip206634 : LoadAt 0x206634 [0x0f,0xb6,0x46,0x1c] 4 8 0 (.base 6 (.d8 0x1c)) :=
  ⟨fun p => read8_ok p 0 (.base 6 (.d8 0x1c))
    (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel⟩

theorem ip20663e : LoadAt 0x20663e [0x44,0x0f,0xb6,0x46,0x1d] 5 8 8 (.base 6 (.d8 0x1d)) :=
  ⟨fun p => read8X_ok p 0x44 0 (.base 6 (.d8 0x1d))
    (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel⟩

theorem ip206650 : LoadAt 0x206650 [0x44,0x0f,0xb6,0x46,0x1e] 5 8 8 (.base 6 (.d8 0x1e)) :=
  ⟨fun p => read8X_ok p 0x44 0 (.base 6 (.d8 0x1e))
    (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel⟩

theorem ip20665b : LoadAt 0x20665b [0x44,0x0f,0xb6,0x56,0x1f] 5 8 10 (.base 6 (.d8 0x1f)) :=
  ⟨fun p => read8X_ok p 0x44 2 (.base 6 (.d8 0x1f))
    (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel⟩

theorem ip20666a : LoadAt 0x20666a [0x0f,0xb6,0x46,0x20] 4 8 0 (.base 6 (.d8 0x20)) :=
  ⟨fun p => read8_ok p 0 (.base 6 (.d8 0x20))
    (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel⟩

theorem ip206674 : LoadAt 0x206674 [0x44,0x0f,0xb6,0x5e,0x21] 5 8 11 (.base 6 (.d8 0x21)) :=
  ⟨fun p => read8X_ok p 0x44 3 (.base 6 (.d8 0x21))
    (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel⟩

theorem ip206690 : LoadAt 0x206690 [0x42,0x0f,0xb7,0x5c,0x1e,0x10] 6 16 3 (.sib 6 (some 11) 0 (.d8 0x10)) :=
  ⟨fun p => read16X_ok p 0x42 3 (.sib 6 (some 11) 0 (.d8 0x10))
    (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel⟩

theorem ip2066cb : LoadAt 0x2066cb [0x0f,0xb6,0x46,0x2e] 4 8 0 (.base 6 (.d8 0x2e)) :=
  ⟨fun p => read8_ok p 0 (.base 6 (.d8 0x2e))
    (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel⟩

theorem ip2066eb : LoadAt 0x2066eb [0x0f,0xb7,0x5e,0x24] 4 16 3 (.base 6 (.d8 0x24)) :=
  ⟨fun p => read16_ok p 3 (.base 6 (.d8 0x24))
    (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel⟩

theorem ip206701 : LoadAt 0x206701 [0x0f,0xb7,0x7e,0x1c] 4 16 7 (.base 6 (.d8 0x1c)) :=
  ⟨fun p => read16_ok p 7 (.base 6 (.d8 0x1c))
    (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel⟩

theorem ip206709 : LoadAt 0x206709 [0x44,0x0f,0xb7,0x4e,0x20] 5 16 9 (.base 6 (.d8 0x20)) :=
  ⟨fun p => read16X_ok p 0x44 1 (.base 6 (.d8 0x20))
    (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel⟩

theorem ip20673c : LoadAt 0x20673c [0x0f,0xb7,0x44,0x06,0x22] 5 16 0 (.sib 6 (some 0) 0 (.d8 0x22)) :=
  ⟨fun p => read16_ok p 0 (.sib 6 (some 0) 0 (.d8 0x22))
    (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel⟩

theorem ip20675e : LoadAt 0x20675e [0x0f,0xb6,0x44,0x06,0x22] 5 8 0 (.sib 6 (some 0) 0 (.d8 0x22)) :=
  ⟨fun p => read8_ok p 0 (.sib 6 (some 0) 0 (.d8 0x22))
    (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel⟩

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter
