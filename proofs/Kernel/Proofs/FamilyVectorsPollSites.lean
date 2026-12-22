import Kernel.Proofs.SlotModel
import Kernel.Proofs.ColdGuardSlotFcntlWord
import Kernel.Proofs.ScheduleRunMode
import Kernel.Proofs.FsRecoverySlotForms
import Kernel.Proofs.FsRecoverySlotInodeForms
import Kernel.Proofs.ScheduleRunPickSites
import Kernel.Proofs.IngressRunSlotRegs
import Kernel.Proofs.IngressRunLogic
import Kernel.Proofs.HighCopyStackRxSites
import Kernel.Proofs.LoaderBoundaryPid
import Kernel.Proofs.EgressRunSlot
import Kernel.Proofs.DwordCompareSlot
import Kernel.Proofs.WordCompareRegs
import Kernel.Proofs.ProcessRunSlot
import Kernel.Proofs.WordCompareOpenModeSites
import Kernel.Proofs.BorrowFormsValidate
import Kernel.Proofs.BorrowFormsPoll

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

slot_rule Borrow.or32Imm8_ok

namespace Borrow.Poll

theorem ip208730 : Site 0x208730 (Form.load32 0 (.base 0 (.d8 8))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208733 : Site 0x208733 (Form.mulImm32 0x48 0xc0 0x1018) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20873a : Site 0x20873a (Direct.ProcessRun.cmpDword (.base 0 (.d32 0x212964)) 0) :=
  ⟨SlotModel.ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.ProcessRun.cmpDword_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208741 : Site 0x208741 (Form.jcc32 4 0x116) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208747 : Site 0x208747 (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208753 : Site 0x208753 (Direct.PrepCert.Form.setByte 2 0xc1) :=
  ⟨SlotModel.PrepParams.RegStep.direct (Direct.PrepCert.Form.setByte_raw _ _ rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip208756 : Site 0x208756 (Direct.PrepPci.shl32 0xe1 2) :=
  ⟨SlotModel.PrepPci.shl32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip208759 : Site 0x208759 (Direct.Borrow.or32Imm8 0xcb 0x18) :=
  ⟨SlotModel.Borrow.or32Imm8_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20875c : Site 0x20875c (Direct.IngressFilter.and32 0xcb) :=
  ⟨SlotModel.IngressFilter.and32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20875e : Site 0x20875e (Form.move32 0xd9) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip208760 : Site 0x208760 (FsRun.Fcntl.store16X 0x42 1 (.sib 5 (some 12) 3 (.d32 0xfffffeb6))) :=
  ⟨FsRun.Fcntl.store16X_ok _ _ _ (by unfold RexNoWPrefix; decide)
      (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRun.Fcntl.store16X_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip20877c : Site 0x20877c (Direct.RandomRun.load32X 0x42 0 (.sib 5 (some 12) 3 (.d32 0xfffffeb0))) :=
  ⟨SlotModel.RandomRun.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide)
      (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.RandomRun.load32X_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208784 : Site 0x208784 (Form.imm32 0xb9 0) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208789 : Site 0x208789 (Direct.PrepMap.test32 0xc0) :=
  ⟨SlotModel.PrepMap.test32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20878b : Site 0x20878b (Form.jcc 8 0xd3) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip20878d : Site 0x20878d (Direct.FsRecovery.Form16.read16X 0x42 3 (.sib 5 (some 12) 3 (.d32 0xfffffeb4))) :=
  ⟨SlotModel.FsRecovery.Form16.read16X_ok _ _ _ (by unfold RexNoWPrefix; decide)
      (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.FsRecovery.Form16.read16X_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208796 : Site 0x208796 (Direct.PrepPci.cmpEax 0x400) :=
  ⟨SlotModel.PrepPci.cmpEax_ok _, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20879b : Site 0x20879b (Form.jcc 5 0x43) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip20879d : Site 0x20879d (Form.imm32 0xb9 0x20) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2087a2 : Site 0x2087a2 (Form.cmpImm32 0x49 0xfe 0x20d210) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip2087a9 : Site 0x2087a9 (Form.jcc 5 0xb5) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2087ab : Site 0x2087ab (Direct.ProcessRun.cmpDword (.rip 0x4d1e) 0) :=
  ⟨SlotModel.ProcessRun.cmpDword_ok _ _ (by trivial) rfl rfl,
    Direct.ProcessRun.cmpDword_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2087b2 : Site 0x2087b2 (Form.jcc 4 0xac) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2087b4 : Site 0x2087b4 (Form.call 0xed7) :=
  ⟨Form.call_ok _, Form.call_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2087b9 : Site 0x2087b9 (Form.move 0x4d 0xf5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2087bc : Site 0x2087bc (Direct.PrepCert.Form.xor32X 0x45 0xf6) :=
  ⟨SlotModel.PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip2087bf : Site 0x2087bf (Direct.PrepMap.test32 0xc0) :=
  ⟨SlotModel.PrepMap.test32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip2087c1 : Site 0x2087c1 (Direct.PrepCert.Form.setByteX 0x41 5 0xc6) :=
  ⟨SlotModel.PrepParams.RegStep.direct
      (Direct.PrepCert.Form.setByteX_raw _ _ _ (by unfold RexPrefix; decide) rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip2087c5 : Site 0x2087c5 (Form.call 0xcc6) :=
  ⟨Form.call_ok _, Form.call_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2087ca : Site 0x2087ca (Direct.PrepMap.lea32X 0x41 1 (.base 14 (.d8 4))) :=
  ⟨SlotModel.PrepMap.lea32X_ok _ _ _ (by unfold RexNoWPrefix; decide)
      (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip2087ce : Site 0x2087ce (Direct.PrepMap.test32 0xc0) :=
  ⟨SlotModel.PrepMap.test32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip2087d0 : Site 0x2087d0 (Direct.PrepMap.cmov32X 0x41 4 0xce) :=
  ⟨SlotModel.PrepMap.cmov32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip2087d4 : Site 0x2087d4 (Form.move 0x4d 0xee) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2087d7 : Site 0x2087d7 (Form.load64 0x4c 5 (.base 5 (.d8 0xb8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load64_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2087db : Site 0x2087db (Direct.IngressFilter.and32 0xd9) :=
  ⟨SlotModel.IngressFilter.and32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip2087dd : Site 0x2087dd (Form.jmp8 0x81) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2087e0 : Site 0x2087e0 (Form.cmp32 0xf8 0x1f) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip2087e3 : Site 0x2087e3 (Form.jcc 7 0x15) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2087e5 : Site 0x2087e5 (Direct.FsRecovery.Form16.read16X 0x41 0 (.sib 14 (some 0) 2 (.d32 0x308))) :=
  ⟨SlotModel.FsRecovery.Form16.read16X_ok _ _ _ (by unfold RexNoWPrefix; decide)
      (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.FsRecovery.Form16.read16X_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2087ee : Site 0x2087ee (Direct.PrepMap.lea32 1 (.base 0 (.d32 0xffffff7f))) :=
  ⟨SlotModel.PrepMap.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip2087f8 : Site 0x2087f8 (Form.jcc 3 4) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2087fa : Site 0x2087fa (Form.xor32 0xd2) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2087fc : Site 0x2087fc (Form.jmp8 0x10) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2087fe : Site 0x2087fe (Direct.RandomRun.dec32 0xc8) :=
  ⟨SlotModel.RandomRun.dec32_ok _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip208800 : Site 0x208800 (Form.lea 0x48 0 (.sib 0 (some 0) 1 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip208804 : Site 0x208804 (Form.lea 0x48 0 (.abs (some 0) 3 0x211d60)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20880c : Site 0x20880c (Direct.PrepCert.Form.immByte 0xb2 1) :=
  ⟨SlotModel.PrepParams.RegStep.direct (Direct.PrepCert.Form.immByte_raw 0xb2 1 (by decide) (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20880e : Site 0x20880e (Form.imm32 0xb9 0x20) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208813 : Site 0x208813 (Direct.PrepCert.Form.testBytes 0xd2) :=
  ⟨SlotModel.PrepParams.RegStep.direct (Direct.PrepCert.Form.testBytes_raw 0xd2 rfl (by decide) (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip208815 : Site 0x208815 (Form.jcc32 4 0xffffff45) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip20881b : Site 0x20881b (Form.load32 2 (.base 0 (.d8 4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip20881e : Site 0x20881e (Form.cmp32 0xfa 4) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip208821 : Site 0x208821 (Form.jcc32 4 0xffffff09) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208827 : Site 0x208827 (Form.imm32 0xb9 5) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip20882c : Site 0x20882c (Form.cmp32 0xfa 3) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20882f : Site 0x20882f (Form.jcc32 5 0xffffff24) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208835 : Site 0x208835 (Form.load32 0 (.base 0 (.d8 8))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208838 : Site 0x208838 (Form.mulImm32 0x48 0xc0 0x1018) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20883f : Site 0x20883f (Form.xor32 0xd2) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208841 : Site 0x208841 (Direct.ProcessRun.cmpDword (.base 0 (.d32 0x212970)) 0) :=
  ⟨SlotModel.ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.ProcessRun.cmpDword_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208848 : Site 0x208848 (Direct.PrepCert.Form.setByte 5 0xc2) :=
  ⟨SlotModel.PrepParams.RegStep.direct (Direct.PrepCert.Form.setByte_raw _ _ rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20884b : Site 0x20884b (Direct.PrepMap.lea32 1 (.base 2 (.d8 0x10))) :=
  ⟨SlotModel.PrepMap.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20884e : Site 0x20884e (Direct.ProcessRun.cmpDword (.base 0 (.d32 0x212968)) 0) :=
  ⟨SlotModel.ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.ProcessRun.cmpDword_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208855 : Site 0x208855 (Direct.PrepMap.cmov32 5 0xca) :=
  ⟨SlotModel.PrepMap.cmov32_ok _ _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip208858 : Site 0x208858 (Form.jmp32 0xfffffefc) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip20885d : Site 0x20885d (Form.imm32 0xb9 8) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208862 : Site 0x208862 (Form.jmp32 0xfffffef2) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _,
    by decide +kernel,by intro s t; rfl⟩

end Borrow.Poll

end Kernel.Proofs.Direct.SlotModel
