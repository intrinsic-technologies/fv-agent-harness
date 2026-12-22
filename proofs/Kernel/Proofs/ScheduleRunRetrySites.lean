import Kernel.Proofs.EgressRunSlot
import Kernel.Proofs.ProcessRunSlot

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000

theorem ip208554 : Site 0x208554 (Form.store64 0x48 2 (.base 5 (.d8 0xc8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.store64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208558 : Site 0x208558 (Form.test64 0x4d 0xed) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20855b : Site 0x20855b (Direct.PrepCert.Form.setByte 4 0xc0) :=
  ⟨PrepParams.RegStep.direct (Direct.PrepCert.Form.setByte_raw _ _ rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20855e : Site 0x20855e (Direct.ProcessRun.cmpDword (.rip 0x4c8b) 0) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.ProcessRun.cmpDword_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208565 : Site 0x208565 (Direct.PrepCert.Form.setByteX 0x41 5 0xc7) :=
  ⟨PrepParams.RegStep.direct (Direct.PrepCert.Form.setByteX_raw _ _ _ (by unfold RexPrefix; decide) rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208569 : Site 0x208569 (Direct.PrepCert.Form.andBytesX 0x41 0xc7) :=
  ⟨PrepParams.RegStep.direct (Direct.PrepCert.Form.andBytesX_raw _ _ (by unfold RexPrefix; decide) rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20856c : Site 0x20856c (Direct.PrepCert.Form.cmpByteX 0x41 0xff 1) :=
  ⟨PrepParams.RegStep.direct (Direct.PrepCert.Form.cmpByteX_raw _ _ _ (by unfold RexPrefix; decide) rfl rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208570 : Site 0x208570 (Form.jcc 5 0xc) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208572 : Site 0x208572 (Form.load64 0x48 7 (.rip 0x4f6f)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.load64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208579 : Site 0x208579 (Form.call 0xffffef6e) :=
  ⟨Form.call_ok _,Form.call_local _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.Schedule
