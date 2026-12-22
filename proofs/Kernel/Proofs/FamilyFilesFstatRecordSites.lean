import Kernel.Proofs.FamilyFilesFstatSites

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

theorem ip202c62 : Site 0x202c62 (Form.load32X 0x41 0 (.base 14 (.d8 4))) :=
  ⟨Form.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202c66 : Site 0x202c66 (Direct.RandomRun.dec32 0xc8) :=
  ⟨RandomRun.dec32_ok _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202c68 : Site 0x202c68 (Form.cmp32 0xf8 1) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202c6b : Site 0x202c6b (Form.jcc 7 0x12) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202c6d : Site 0x202c6d (Form.load32X 0x41 6 (.base 14 (.d8 8))) :=
  ⟨Form.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202c71 : Site 0x202c71 (Form.lea 0x48 7 (.base 5 (.d8 0xc8))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202c75 : Site 0x202c75 (Form.call 0xb26) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202c7a : Site 0x202c7a (Form.move 0x4c 0xff) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202c7d : Site 0x202c7d (Form.jmp8 0x1c) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202c7f : Site 0x202c7f (Form.storeImm 0x48 (.base 5 (.d8 0xc8)) 1) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202c87 : Site 0x202c87 (FsRecovery.Fork.storeImm32 (.base 5 (.d8 0xd8)) 0x1180) :=
  ⟨FsRecovery.Fork.storeImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Fork.storeImm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202c8e : Site 0x202c8e (Form.move 0x4c 0xff) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202c91 : Site 0x202c91 (Form.load32X 0x41 0 (.base 15 (.d32 0x2bc))) :=
  ⟨Form.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202c98 : Site 0x202c98 (Form.store32 0 (.base 5 (.d8 0xdc))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2037a0 : Site 0x2037a0 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2037a1 : Site 0x2037a1 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2037a4 : Site 0x2037a4 (Form.move32 0xf0) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2037a6 : Site 0x2037a6 (Form.mulImm32 0x48 0xc0 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2037ad : Site 0x2037ad (Form.storeImm 0x48 (.base 7 .none) 1) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2037b4 : Site 0x2037b4 (Form.load64 0x48 1 (.base 0 (.d32 0x222ae0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.load64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2037bb : Site 0x2037bb (Form.store64 0x48 1 (.base 7 (.d8 8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.store64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2037bf : Site 0x2037bf (Form.load32 1 (.base 0 (.d32 0x222af0))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2037c5 : Site 0x2037c5 (Form.store32 1 (.base 7 (.d8 0x10))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2037c8 : Site 0x2037c8 (Form.load32 2 (.base 0 (.d32 0x222af4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2037ce : Site 0x2037ce (Form.store32 2 (.base 7 (.d8 0x14))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2037d1 : Site 0x2037d1 (Direct.PrepMemory.andImm32 0xe1 0xf000) :=
  ⟨PrepMemory.andImm32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2037d7 : Site 0x2037d7 (Direct.PrepMap.cmpImm32 0xf9 0x4000) :=
  ⟨PrepMap.cmpImm32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2037dd : Site 0x2037dd (Form.jcc 5 4) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2037df : Site 0x2037df (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2037e1 : Site 0x2037e1 (Form.jmp8 7) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2037e3 : Site 0x2037e3 (Form.load64 0x48 0 (.base 0 (.d32 0x222ae8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.load64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2037ea : Site 0x2037ea (Form.store64 0x48 0 (.base 7 (.d8 0x18))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.store64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2037ee : Site 0x2037ee (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2037ef : Site 0x2037ef (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
