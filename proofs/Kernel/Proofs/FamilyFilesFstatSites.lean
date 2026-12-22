import Kernel.Proofs.FamilyPathsResolveSites

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

theorem ip202c39 : Site 0x202c39 (Direct.RandomRun.dec32 0xc9) :=
  ⟨RandomRun.dec32_ok _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202c3b : Site 0x202c3b (Form.lea 0x48 0 (.sib 1 (some 1) 1 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202c3f : Site 0x202c3f (Form.lea 0x4c 6 (.abs (some 0) 3 0x211d60)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202c47 : Site 0x202c47 (PrepCert.Form.immByte 0xb1 1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.immByte_raw 0xb1 1 (by decide) (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202c49 : Site 0x202c49 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202c4b : Site 0x202c4b (Form.test8 0xc9) :=
  ⟨Form.test8_ok _ rfl, Form.test8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202c4d : Site 0x202c4d (Form.jcc 4 0x5d) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202c4f : Site 0x202c4f (Form.move 0x49 0xff) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202c52 : Site 0x202c52 (Form.lea 0x48 7 (.base 5 (.d8 0xc8))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202c56 : Site 0x202c56 (Form.imm32 0xba 0x20) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202c5b : Site 0x202c5b (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202c5d : Site 0x202c5d (Form.call 0x428e) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
