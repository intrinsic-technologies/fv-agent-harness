import Kernel.Proofs.NanoTimeSlotForms
import Kernel.Proofs.FamilyPathsResolveSites

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

theorem ip204410 : Site 0x204410 (Form.store64 0x48 3 (.base 5 (.d8 0xc8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.store64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip204414 : Site 0x204414 (Form.cmpImm32 0x49 0xff 0x1000) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20441b : Site 0x20441b (Form.imm32 0xb8 0x1000) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204420 : Site 0x204420 (Form.cmov64 0x49 2 0xc7) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip204424 : Site 0x204424 (Form.imm64 0x48 0xba 0x38e38e38e38e38f) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20442e : Site 0x20442e (Form.mul64 0x48 0xe2) :=
  ⟨Form.mul64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.mul64_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204431 : Site 0x204431 (Form.store64 0x48 2 (.base 5 (.d8 0xb8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.store64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip204435 : Site 0x204435 (Form.load32X 0x44 6 (.base 1 (.d8 8))) :=
  ⟨Form.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.load32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip204439 : Site 0x204439 (Form.load64 0x4c 4 (.base 1 (.d8 0x10))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.load64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20443d : Site 0x20443d (Form.xor32 0xff) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20443f : Site 0x20443f (Form.jmp8 0x20) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
