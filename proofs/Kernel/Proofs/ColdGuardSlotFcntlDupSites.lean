import Kernel.Proofs.ColdGuardSlotFcntlSites
import Kernel.Proofs.FsRecoverySlotInodeForms
import Kernel.Proofs.UserCopyRunSlotLeaf

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip202f6d : Site 0x202f6d (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide),
    Form.push_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f6e : Site 0x202f6e (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f71 : Site 0x202f71 (Form.pushX 0x41 0x57) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f73 : Site 0x202f73 (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f75 : Site 0x202f75 (Form.pushX 0x41 0x55) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f77 : Site 0x202f77 (Form.pushX 0x41 0x54) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f79 : Site 0x202f79 (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide),
    Form.push_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f7a : Site 0x202f7a (Form.push 0x50) :=
  ⟨Form.push_ok _ (by decide),
    Form.push_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f7b : Site 0x202f7b (Form.cmpImm32 0x48 0xfa 0x406) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f82 : Site 0x202f82 (Direct.PrepCert.Form.setByteX 0x41 4 0xc5) :=
  ⟨PrepParams.RegStep.direct (Direct.PrepCert.Form.setByteX_raw _ _ _ (by unfold RexPrefix; decide) rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f86 : Site 0x202f86 (Form.move32 0xf1) :=
  ⟨Form.move32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f88 : Site 0x202f88 (Direct.FsRecovery.Form16.read16X 0x44 6 (.sib 7 (some 1) 2 (.d32 0x308))) :=
  ⟨FsRecovery.Form16.read16X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.FsRecovery.Form16.read16X_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f9a : Site 0x202f9a (Direct.PrepCert.Form.move32X 0x44 0xf1) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f9d : Site 0x202f9d (Direct.RandomRun.dec32 0xc9) :=
  ⟨RandomRun.dec32_ok _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f9f : Site 0x202f9f (Form.lea 0x48 1 (.sib 1 (some 1) 1 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202fa3 : Site 0x202fa3 (FsRecovery.Fork.incMem32 (.abs (some 1) 3 0x211d60)) :=
  ⟨FsRecovery.Fork.incMem32_ok _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Fork.incMem32_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202faa : Site 0x202faa (Direct.PrepCert.Form.move32X 0x41 0xc4) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202fad : Site 0x202fad (Direct.FsRecovery.Form16.read16X 0x42 1 (.sib 7 (some 12) 2 (.d32 0x308))) :=
  ⟨FsRecovery.Form16.read16X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.FsRecovery.Form16.read16X_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202fb6 : Site 0x202fb6 (Direct.PrepMap.test32 0xc9) :=
  ⟨PrepMap.test32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202fb8 : Site 0x202fb8 (Form.jcc 4 0x2b) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202ffd : Site 0x202ffd (Form.add8 0x48 0xc4 8) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.add8_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip203001 : Site 0x203001 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide),
    Form.pop_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip203002 : Site 0x203002 (Form.popX 0x41 0x5c) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    Form.popX_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip203004 : Site 0x203004 (Form.popX 0x41 0x5d) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    Form.popX_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip203006 : Site 0x203006 (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    Form.popX_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip203008 : Site 0x203008 (Form.popX 0x41 0x5f) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    Form.popX_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip20300a : Site 0x20300a (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide),
    Form.pop_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip20300b : Site 0x20300b (Form.ret) :=
  ⟨Form.ret_ok,
    Form.ret_local,
    by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
