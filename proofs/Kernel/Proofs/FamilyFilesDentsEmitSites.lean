import Kernel.Proofs.FamilyVectorIOSlotSites
import Kernel.Proofs.IngressRunLogic
import Kernel.Proofs.FsRecoveryCloseForms

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip2044ea : Site 0x2044ea (Form.store64 0x48 7 (.base 5 (.d8 0xb0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2044ee : Site 0x2044ee (Form.lea 0x4c 5 (.abs (some 7) 3 0)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2044f6 : Site 0x2044f6 (Form.lea 0x4a 3 (.abs (some 13) 3 0)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2044fe : Site 0x2044fe (Form.add64 0x4c 0xeb) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204501 : Site 0x204501 (Form.lea 0x4a 7 (.abs (some 13) 3 0x629980)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204509 : Site 0x204509 (Form.add64 0x4c 0xef) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20450c : Site 0x20450c (Form.imm32 0xba 0x48) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204511 : Site 0x204511 (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204513 : Site 0x204513 (Form.call 0x29d8) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204518 : Site 0x204518 (Form.move32X 0x44 0xf8) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.move32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20451b : Site 0x20451b (Form.mulImm32 0x48 0xc0 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204522 : Site 0x204522 (Form.load64 0x4c 4 (.base 0 (.d32 0x222ae0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204529 : Site 0x204529 (Form.store64 0x4f 4 (.sib 13 (some 13) 3 (.d32 0x629980))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204531 : Site 0x204531
    (FsRecovery.Close.storeImm16X 0x43 (.sib 13 (some 13) 3 (.d32 0x629988)) 0x48) :=
  ⟨FsRecovery.Close.storeImm16X_ok _ _ _ (by unfold RexNoWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,FsRecovery.Close.storeImm16X_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip20453c : Site 0x20453c (Form.load32 1 (.base 0 (.d32 0x222af0))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204542 : Site 0x204542 (Form.imm32 0xba 0xf000) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204547 : Site 0x204547 (Direct.IngressFilter.and32 0xd1) :=
  ⟨SlotModel.IngressFilter.and32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip204549 : Site 0x204549 (Direct.PrepMap.cmpImm32 0xf9 0x4000) :=
  ⟨PrepMap.cmpImm32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip20454f : Site 0x20454f (Form.setByte 5 0xc1) :=
  ⟨Form.setByte_ok _ _ rfl (by decide), Form.setByte_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204552 : Site 0x204552 (Form.shl8 0xe1 2) := by
  refine ⟨?_, Form.shl8_local _ _, by decide +kernel, by intro s t; rfl⟩
  apply SlotModel.PrepParams.RegStep.direct
  apply Direct.PrepParams.aluRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.shl_r8_imm8_step s h 0xe1 2 rfl rfl (by decide) hc lo

theorem ip204555 : Site 0x204555 (Direct.PrepCert.Form.addByte 0xc1 4) :=
  ⟨SlotModel.PrepParams.RegStep.direct (Direct.PrepCert.Form.addByte_raw _ _ rfl rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip204558 : Site 0x204558 (Form.store8X 0x43 1 (.sib 13 (some 13) 3 (.d32 0x62998a))) :=
  ⟨Form.store8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204560 : Site 0x204560 (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204562 : Site 0x204562 (Form.nop [0x66,0x66,0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204570 : Site 0x204570 (Form.read8 2 (.sib 0 (some 1) 0 (.d32 0x222b08))) :=
  ⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.read8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204578 : Site 0x204578 (Form.test8 0xd2) :=
  ⟨Form.test8_ok _ rfl, Form.test8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20457a : Site 0x20457a (Form.jcc32 4 0xfffffed0) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204580 : Site 0x204580 (Form.store8 2 (.sib 3 (some 1) 0 (.d32 0x62998b))) :=
  ⟨Form.store8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl (by decide), Form.store8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204587 : Site 0x204587 (Form.inc64 0x48 0xc1) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20458a : Site 0x20458a (Form.compare8 0x48 0xf9 0x3c) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20458e : Site 0x20458e (Form.jcc 5 0xe0) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204590 : Site 0x204590 (Form.jmp32 0xfffffebb) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
