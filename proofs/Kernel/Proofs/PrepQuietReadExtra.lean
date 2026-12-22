import Kernel.Proofs.FsRecoverySlotForms
import Kernel.Proofs.ScheduleRunMode
import Kernel.Proofs.EgressRunSlot
import Kernel.Proofs.RandomRunSlotCore
import Kernel.Proofs.WordCompareRex
import Kernel.Proofs.DwordCompareSlot

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

theorem ip20253b :
    Site 0x20253b (Direct.FsRecovery.Form16.read16 6 (.sib 7 (some 6) 2 (.d32 0x308))) :=
  ⟨FsRecovery.Form16.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.FsRecovery.Form16.read16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202553 : Site 0x202553 (PrepCert.Form.testBytesX 0x40 0xf6) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.testBytesX_raw _ _ (by unfold RexPrefix; decide) rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20255d : Site 0x20255d (Direct.RandomRun.dec32 0xce) :=
  ⟨RandomRun.dec32_ok _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20256b : Site 0x20256b (PrepCert.Form.immByteX 0x40 0xb6 1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.immByteX_raw _ _ _ (by unfold RexPrefix; decide)
    (by decide)),Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202570 : Site 0x202570 (PrepCert.Form.testBytesX 0x40 0xf6) :=
  ⟨ip202553.checked,ip202553.stable,by decide +kernel,ip202553.trace⟩

theorem ip202589 :
    Site 0x202589 (Direct.RandomRun.load32X 0x41 0 (.sib 12 none 0 (.d8 4))) :=
  ⟨RandomRun.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,Direct.RandomRun.load32X_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2025b2 :
    Site 0x2025b2 (Direct.RandomRun.load32X 0x41 0 (.sib 12 none 0 (.d8 8))) :=
  ⟨RandomRun.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,Direct.RandomRun.load32X_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2025be :
    Site 0x2025be (Direct.RandomRun.load32X 0x41 0 (.base 13 (.d32 0x212970))) :=
  ⟨RandomRun.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,Direct.RandomRun.load32X_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202672 :
    Site 0x202672 (Direct.RandomRun.load32X 0x41 0 (.sib 12 none 0 (.d8 12))) :=
  ⟨RandomRun.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,Direct.RandomRun.load32X_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202677 : Site 0x202677 (Direct.PrepMap.and32Imm8 0xe0 3) :=
  ⟨PrepMap.and32Imm8_ok _ _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip2026ba :
    Site 0x2026ba (Direct.RandomRun.load32X 0x41 7 (.sib 12 none 0 (.d8 8))) :=
  ⟨RandomRun.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,Direct.RandomRun.load32X_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip20270e : Site 0x20270e (PrepCert.Form.setByte 5 0xc0) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.setByte_raw _ _ rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.SysRead
