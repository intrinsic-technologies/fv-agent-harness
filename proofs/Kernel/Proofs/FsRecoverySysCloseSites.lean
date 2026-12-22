import Kernel.Proofs.ColdGuardSlotFcntlLookup
import Kernel.Proofs.NetRunLegacy
import Kernel.Proofs.FsRecoverySlotInodeForms

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 8192

theorem ip202ac0 : Site 0x202ac0 (Form.signed32 0x48 0xc0 0xfffffff7) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),Direct.FsRun.BadFd.closeSites.load.bytes,by intro s t; rfl⟩

theorem ip202ac7 : Site 0x202ac7 (Form.compare8 0x48 0xfe 31) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.compare8_local _ _ _,Direct.FsRun.BadFd.closeSites.cmp.bytes,by intro s t; rfl⟩

theorem ip202acb : Site 0x202acb (Form.jcc 7 0x1d) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,Direct.FsRun.BadFd.closeSites.above.bytes,by intro s t; rfl⟩

theorem ip202acd : Site 0x202acd (Form.imm32 0xb8 0xffffff7f) :=
  ⟨Form.imm32_ok _ _ (by decide),
    Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202ad2 : Site 0x202ad2 (Direct.RandomRun.addLoad32 0 (.sib 7 (some 6) 2 (.d32 0x308))) :=
  ⟨RandomRun.addLoad32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.RandomRun.addLoad32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202ad9 : Site 0x202ad9 (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl,
    Form.xor32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip202adf : Site 0x202adf (Direct.PrepCert.Form.setByte 3 0xc1) :=
  ⟨PrepParams.RegStep.direct (Direct.PrepCert.Form.setByte_raw _ _ rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202ae2 : Site 0x202ae2 (Form.lea 0x48 0 (.sib 1 (some 1) 3 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202ae6 : Site 0x202ae6 (Form.add8 0x48 0xc0 0xf7) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.add8_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202aea : Site 0x202aea (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),Direct.FsRun.BadFd.closeSites.test.bytes,by intro s t; rfl⟩

theorem ip202aed : Site 0x202aed (Form.jcc 4 1) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,Direct.FsRun.BadFd.closeSites.branch.bytes,by intro s t; rfl⟩

theorem ip202aef : Site 0x202aef (Form.ret) :=
  ⟨Form.ret_ok,
    Form.ret_local,Direct.FsRun.BadFd.closeSites.ret.bytes,by intro s t; rfl⟩

theorem ip202af0 : Site 0x202af0 (Form.move32 0xf1) :=
  ⟨Form.move32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202af2 : Site 0x202af2 (Direct.FsRecovery.Form16.read16 0 (.sib 7 (some 1) 2 (.d32 0x308))) :=
  ⟨Form16.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.FsRecovery.Form16.read16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202afa : Site 0x202afa (Form.legacyStoreImm16 (.sib 7 (some 1) 2 (.d32 0x308)) 0) :=
  ⟨Form.legacyStoreImm16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.legacyStoreImm16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202b04 : Site 0x202b04 (Form.legacyStoreImm8 (.sib 7 (some 1) 2 (.d32 0x30a)) 0) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.legacyStoreImm8_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202b0c : Site 0x202b0c (Direct.PrepMap.test32 0xc0) :=
  ⟨PrepMap.test32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202b0e : Site 0x202b0e (Form.jcc 4 0x11) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202b10 : Site 0x202b10 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide),
    Form.push_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip202b11 : Site 0x202b11 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202b14 : Site 0x202b14 (Direct.RandomRun.dec32 0xc8) :=
  ⟨RandomRun.dec32_ok _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202b16 : Site 0x202b16 (Form.move32 0xc7) :=
  ⟨Form.move32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202b18 : Site 0x202b18 (Form.call 0xfffff6c3) :=
  ⟨Form.call_ok _,
    Form.call_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip202b1d : Site 0x202b1d (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl,
    Form.xor32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip202b1f : Site 0x202b1f (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide),
    Form.pop_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip202b20 : Site 0x202b20 (Form.ret) :=
  ⟨Form.ret_ok,
    Form.ret_local,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
