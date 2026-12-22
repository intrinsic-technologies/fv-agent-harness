import Kernel.Proofs.PrepMapCompare

namespace Kernel.Proofs.Direct.PrepMap.Compare
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure Checked (pc : Addr) (c : Compare) : Prop where
  raw : c.Raw
  bytes : Encoded pc c.bytes
  running : pc ≠ 0x208000 ∧ pc ≠ 0x2074a0

theorem ip20a618 : Checked 0x20a618 (imm8 (.base 5 (.d8 0xd0)) 0) :=
  ⟨imm8_raw _ _ (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel,by decide⟩

theorem ip20a61f : Checked 0x20a61f (imm8 (.base 5 (.d8 0xc8)) 0) :=
  ⟨imm8_raw _ _ (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel,by decide⟩

theorem ip20a742 : Checked 0x20a742 (imm32 (.sib 5 (some 1) 3 (.d32 0xffffff50)) 0xfffff) :=
  ⟨imm32_raw _ _ (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel,by decide⟩

theorem ip20a82a : Checked 0x20a82a (imm8X 0x41 (.base 11 (.d8 0x14)) 1) :=
  ⟨imm8X_raw _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,by decide +kernel,by decide⟩

theorem ip20a8ee : Checked 0x20a8ee (memReg64 0x4c 2 (.base 5 (.d32 0xffffff30))) :=
  ⟨memReg64_raw _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,by decide +kernel,by decide⟩

theorem ip20a8fb : Checked 0x20a8fb (regMem64 0x4c 6 (.base 5 (.d8 0xb0))) :=
  ⟨regMem64_raw _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,by decide +kernel,by decide⟩

theorem ip20a907 : Checked 0x20a907 (memReg64 0x4c 2 (.base 5 (.d32 0xffffff38))) :=
  ⟨memReg64_raw _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,by decide +kernel,by decide⟩

end Kernel.Proofs.Direct.PrepMap.Compare
