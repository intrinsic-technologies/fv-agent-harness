import Kernel.Proofs.FsRecoverySlotInode

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Truncate
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelTables.RuntimeInode.Release
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

theorem ip203270 : Site 0x203270 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203271 : Site 0x203271 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203274 : Site 0x203274 (Form.move32 0xf8) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203276 : Site 0x203276 (Form.mulImm32 0x48 0xc0 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20327d : Site 0x20327d (Form.xor32 0xd2) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20327f : Site 0x20327f (Form.jmp8 0x1b) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203290 : Site 0x203290 (Form.inc64 0x48 0xc2) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203293 : Site 0x203293 (Form.cmpImm32 0x48 0xfa 0x800) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20329a : Site 0x20329a (Form.jcc 4 0x2f) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20329c : Site 0x20329c (Form.load32 1 (.sib 0 (some 2) 2 (.d32 0x222b48))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2032a3 : Site 0x2032a3 (Direct.PrepMap.test32 0xc9) :=
  ⟨PrepMap.test32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2032a5 : Site 0x2032a5 (Form.jcc 4 0xe9) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2032a7 : Site 0x2032a7 (Direct.RandomRun.dec32 0xc9) :=
  ⟨RandomRun.dec32_ok _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2032a9 : Site 0x2032a9 (Form.signed32 0x48 0xc6 0xfffffffe) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2032b0 : Site 0x2032b0 (Direct.FsRecovery.Inode.rolCL 0x48 0xc6) :=
  ⟨FsRecovery.Inode.rolCL_ok _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2032b3 : Site 0x2032b3 (Direct.FsRecovery.Inode.shr32 0xe9 6) :=
  ⟨FsRecovery.Inode.shr32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2032b6 : Site 0x2032b6 (FsRecovery.Inode.andMem64 0x48 6 (.abs (some 1) 3 0x429300)) :=
  ⟨FsRecovery.Inode.andMem64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Inode.andMem64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2032be : Site 0x2032be (FsRecovery.Fork.storeImm32 (.sib 0 (some 2) 2 (.d32 0x222b48)) 0) :=
  ⟨FsRecovery.Fork.storeImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Fork.storeImm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2032c9 : Site 0x2032c9 (Form.jmp8 0xc5) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2032cb : Site 0x2032cb (Form.storeImm 0x48 (.base 0 (.d32 0x222ae8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2032d6 : Site 0x2032d6 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2032d7 : Site 0x2032d7 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Truncate
