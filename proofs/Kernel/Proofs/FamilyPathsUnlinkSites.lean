import Kernel.Proofs.FamilyPathsMkdirSites

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Unlink
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip204a0d : Site 0x204a0d (Form.test64 0x48 0xc9) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204a10 : Site 0x204a10 (Form.jcc32 4 0x87) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204a16 : Site 0x204a16 (Form.lea 0x48 0 (.base 2 (.d32 0x222ae0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204a1d : Site 0x204a1d (Form.cmpMem8 0x48 (.base 0 .none) 0) :=
  ⟨Form.cmpMem8_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204a21 : Site 0x204a21 (Form.jcc 4 0x7a) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204a23 : Site 0x204a23 (Form.cmpMem32Imm8 (.base 2 (.d32 0x222b00)) 0) :=
  ⟨Form.cmpMem32Imm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem32Imm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204a2a : Site 0x204a2a (Form.jcc 5 0x71) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204a2c : Site 0x204a2c (Form.lea 0x48 6 (.base 2 (.d32 0x222af0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204a33 : Site 0x204a33 (Form.xor32 0xff) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204a35 : Site 0x204a35 (Form.jmp8 0xc) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204a37 : Site 0x204a37 (Form.inc64 0x48 0xc7) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204a3a : Site 0x204a3a (Form.cmpImm32 0x48 0xff 0x800) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204a41 : Site 0x204a41 (Form.jcc 4 0x3b) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204a43 : Site 0x204a43 (Form.load32 1 (.sib 2 (some 7) 2 (.d32 0x222b48))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204a4a : Site 0x204a4a (Direct.PrepMap.test32 0xc9) :=
  ⟨PrepMap.test32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204a4c : Site 0x204a4c (Form.jcc 4 0xe9) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204a4e : Site 0x204a4e (Direct.RandomRun.dec32 0xc9) :=
  ⟨RandomRun.dec32_ok _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204a50 : Site 0x204a50 (Form.signed32 0x49 0xc0 0xfffffffe) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204a57 : Site 0x204a57 (Direct.FsRecovery.Inode.rolCL 0x49 0xc0) :=
  ⟨FsRecovery.Inode.rolCL_ok _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204a5a : Site 0x204a5a (Direct.FsRecovery.Inode.shr32 0xe9 6) :=
  ⟨FsRecovery.Inode.shr32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204a5d : Site 0x204a5d (FsRecovery.Inode.andMem64 0x4c 0 (.abs (some 1) 3 0x429300)) :=
  ⟨FsRecovery.Inode.andMem64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Inode.andMem64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204a65 : Site 0x204a65 (FsRecovery.Fork.storeImm32 (.sib 2 (some 7) 2 (.d32 0x222b48)) 0) :=
  ⟨FsRecovery.Fork.storeImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Fork.storeImm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204a70 : Site 0x204a70 (Form.jmp8 0xc5) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204a7e : Site 0x204a7e (Form.storeImm 0x48 (.base 2 (.d32 0x222ae8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204a89 : Site 0x204a89 (Form.storeImm 0x48 (.base 0 .none) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204a90 : Site 0x204a90 (FsRecovery.Fork.storeImm32 (.base 6 .none) 0) :=
  ⟨FsRecovery.Fork.storeImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Fork.storeImm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip204a96 : Site 0x204a96 (FsRecovery.Inode.storeImm8 (.base 2 (.d32 0x222b08)) 0) :=
  ⟨FsRecovery.Inode.storeImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Inode.storeImm8_local _ _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Unlink
