import Kernel.Proofs.RandomRunSlotCore
import Kernel.Proofs.FsRunBadFd
import Kernel.Proofs.EgressRunSlot
import Kernel.Proofs.FsRecoverySlotForms
import Kernel.Proofs.WordCompareScan

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip202ec0 : Site 0x202ec0 (Form.signed32 0x48 0xc0 0xfffffff7) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Direct.FsRun.BadFd.fcntlSites.load.bytes,by intro s t; rfl⟩

theorem ip202ec7 : Site 0x202ec7 (Form.compare8 0x48 0xfe 31) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.compare8_local _ _ _,
    Direct.FsRun.BadFd.fcntlSites.cmp.bytes,by intro s t; rfl⟩

theorem ip202ecb : Site 0x202ecb (Form.jcc 7 0x1f) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,
    Direct.FsRun.BadFd.fcntlSites.above.bytes,by intro s t; rfl⟩

theorem ip202ecd : Site 0x202ecd (Form.imm32 0xb8 0xffffff7f) :=
  ⟨Form.imm32_ok _ _ (by decide),
    Form.imm32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202ed2 : Site 0x202ed2 (Direct.RandomRun.addLoad32 0 (.sib 7 (some 6) 2 (.d32 0x308))) :=
  ⟨RandomRun.addLoad32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.RandomRun.addLoad32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202ed9 : Site 0x202ed9 (Direct.PrepCert.Form.xor32X 0x45 0xc0) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202ee0 : Site 0x202ee0 (Direct.PrepCert.Form.setByteX 0x41 3 0xc0) :=
  ⟨PrepParams.RegStep.direct (Direct.PrepCert.Form.setByteX_raw _ _ _ (by unfold RexPrefix; decide) rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202ee4 : Site 0x202ee4 (Form.lea 0x4b 0 (.sib 8 (some 8) 3 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202ee8 : Site 0x202ee8 (Form.add8 0x48 0xc0 0xf7) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.add8_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202eec : Site 0x202eec (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    Direct.FsRun.BadFd.fcntlSites.test.bytes,by intro s t; rfl⟩

theorem ip202eef : Site 0x202eef (Form.jcc 4 1) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,
    Direct.FsRun.BadFd.fcntlSites.branch.bytes,by intro s t; rfl⟩

theorem ip202ef1 : Site 0x202ef1 (Form.ret) :=
  ⟨Form.ret_ok,
    Form.ret_local,
    Direct.FsRun.BadFd.fcntlSites.ret.bytes,by intro s t; rfl⟩

theorem ip202ef2 : Site 0x202ef2 (Form.signed32 0x48 0xc0 0xffffffea) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202ef9 : Site 0x202ef9 (Form.compare8 0x48 0xfa 1) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.compare8_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202efd : Site 0x202efd (Form.jcc 15 0x19) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202eff : Site 0x202eff (Form.test64 0x48 0xd2) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f02 : Site 0x202f02 (Form.jcc 4 0x23) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f04 : Site 0x202f04 (Form.compare8 0x48 0xfa 1) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.compare8_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f08 : Site 0x202f08 (Form.jcc 5 0xe7) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f0a : Site 0x202f0a (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl,
    Form.xor32_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f17 : Site 0x202f17 (Form.ret) :=
  ⟨Form.ret_ok,
    Form.ret_local,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f18 : Site 0x202f18 (Form.compare8 0x48 0xfa 2) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.compare8_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f1c : Site 0x202f1c (Form.jcc 4 0x2e) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f1e : Site 0x202f1e (Form.cmpImm32 0x48 0xfa 0x406) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f25 : Site 0x202f25 (Form.jcc 5 0xca) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f62 : Site 0x202f62 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl,
    Form.xor32_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f64 : Site 0x202f64 (Form.ret) :=
  ⟨Form.ret_ok,
    Form.ret_local,
    by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
