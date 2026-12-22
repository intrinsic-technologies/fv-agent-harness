import Kernel.Proofs.DwordCompare

namespace Kernel.Proofs.Direct.DwordCompare
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem ip200cae : Site 0x200cae (imm8X 0x41 (.base 15 (.d32 0x20d4c0)) 0x1) :=
  ⟨imm8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    imm8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip200fc5 : Site 0x200fc5 (memRegX 0x44 7 (.rip 0xc22c)) :=
  ⟨memRegX_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    memRegX_local _ _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip200fd8 : Site 0x200fd8 (memRegX 0x44 7 (.rip 0xc211)) :=
  ⟨memRegX_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    memRegX_local _ _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip201018 : Site 0x201018 (regMem 2 (.base 3 (.d32 0x2b4))) :=
  ⟨regMem_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    regMem_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201404 : Site 0x201404 (imm32 (.rip 0xbde6) 0x7ffffffe) :=
  ⟨imm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201dcd : Site 0x201dcd (memRegX 0x45 7 (.base 13 (.d32 0x20d4c4))) :=
  ⟨memRegX_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    memRegX_local _ _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip201ddd : Site 0x201ddd (regMemX 0x41 0 (.sib 12 none 0 (.d32 0x2b4))) :=
  ⟨regMemX_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    regMemX_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201f97 : Site 0x201f97 (memRegX 0x44 6 (.rip 0xb252)) :=
  ⟨memRegX_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    memRegX_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202706 : Site 0x202706 (imm8X 0x41 (.base 13 (.d32 0x212968)) 0x0) :=
  ⟨imm8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    imm8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2027a6 : Site 0x2027a6 (imm8X 0x41 (.base 14 (.d32 0x212964)) 0x0) :=
  ⟨imm8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    imm8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203e17 : Site 0x203e17 (regMemX 0x41 0 (.base 14 (.d32 0x2bc))) :=
  ⟨regMemX_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    regMemX_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204da1 : Site 0x204da1 (regMem 0 (.base 3 (.d32 0x2bc))) :=
  ⟨regMem_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    regMem_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205086 : Site 0x205086 (regMemX 0x41 6 (.base 14 (.d32 0x2bc))) :=
  ⟨regMemX_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    regMemX_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208546 : Site 0x208546 (imm8X 0x41 (.base 14 (.d32 0x20d4c0)) 0x2) :=
  ⟨imm8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    imm8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip2085c2 : Site 0x2085c2 (imm8X 0x41 (.base 14 (.d32 0x20d4c0)) 0x2) :=
  ⟨imm8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    imm8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2086de : Site 0x2086de (imm8X 0x41 (.base 14 (.d32 0x2b0)) 0x2) :=
  ⟨imm8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    imm8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip208749 : Site 0x208749 (imm32 (.base 0 (.d32 0x212970)) 0x1000) :=
  ⟨imm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208e9a : Site 0x208e9a (imm32 (.base 5 (.d32 0xfffffef0)) 0x5dc) :=
  ⟨imm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2099d6 : Site 0x2099d6 (imm32 (.base 3 (.d8 0x28)) 0x5dc) :=
  ⟨imm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.DwordCompare
