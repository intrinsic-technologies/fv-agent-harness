import Kernel.Proofs.ColdGuardSlotFcntlBytes
import Kernel.Proofs.WordCompareRegs
import Kernel.Proofs.NetRunTxCursorSites
import Kernel.Proofs.NetRunLegacy

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def andR14 : Form :=
  Direct.PrepParams.byteAlu [0x41,0x80,0xe6,2] 14 1 fun x q =>
    andSpec (oracleBit q) (x.regs[14].setWidth 8) 2

theorem andR14_ok : Verified andR14 := by
  apply PrepParams.RegStep.direct
  apply Direct.PrepParams.aluRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.and_r8_imm8_rex_step s h 0x41 0xe6 2 (by unfold RexPrefix; decide)
    rfl rfl hc lo

theorem ip202df0 : Site 0x202df0 (Form.signed32 0x48 0xc0 0xfffffff7) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202df7 : Site 0x202df7 (Form.compare8 0x48 0xfe 31) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.compare8_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202dfb : Site 0x202dfb (Form.jcc 7 0x1d) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202dfd : Site 0x202dfd (Form.imm32 0xb8 0xffffff7f) :=
  ⟨Form.imm32_ok _ _ (by decide),
    Form.imm32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202e02 : Site 0x202e02 (Direct.RandomRun.addLoad32 0 (.sib 7 (some 6) 2 (.d32 0x308))) :=
  ⟨RandomRun.addLoad32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.RandomRun.addLoad32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202e09 : Site 0x202e09 (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202e0b : Site 0x202e0b (Direct.WordCompare.regImm8 0xf8 0x80) :=
  WordCompare.ip202e0b

theorem ip202e0f : Site 0x202e0f (Direct.PrepCert.Form.setByte 3 0xc1) :=
  ⟨PrepParams.RegStep.direct (Direct.PrepCert.Form.setByte_raw _ _ rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202e12 : Site 0x202e12 (Form.lea 0x48 0 (.sib 1 (some 1) 3 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202e16 : Site 0x202e16 (Form.add8 0x48 0xc0 0xf7) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.add8_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202e1a : Site 0x202e1a (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202e1d : Site 0x202e1d (Form.jcc 4 1) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202e1f : Site 0x202e1f (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip202e20 : Site 0x202e20 (Form.signed32 0x48 0xc0 0xfffffff7) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202e27 : Site 0x202e27 (Form.compare8 0x48 0xfa 31) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.compare8_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202e2b : Site 0x202e2b (Form.jcc 7 0xf2) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202e2d : Site 0x202e2d (Form.cmp64 0x48 0xd6) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202e30 : Site 0x202e30 (Form.jcc 5 4) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202e32 : Site 0x202e32 (Form.move 0x48 0xd0) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202e35 : Site 0x202e35 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip202e36 : Site 0x202e36 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202e37 : Site 0x202e37 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202e3a : Site 0x202e3a (Form.pushX 0x41 0x57) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202e3c : Site 0x202e3c (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202e3e : Site 0x202e3e (Form.pushX 0x41 0x54) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202e40 : Site 0x202e40 (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202e41 : Site 0x202e41 (Form.move32 0xf0) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202e43 : Site 0x202e43 (Direct.FsRecovery.Form16.read16 3 (.sib 7 (some 0) 2 (.d32 0x308))) :=
  ⟨FsRecovery.Form16.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.FsRecovery.Form16.read16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202e4b : Site 0x202e4b (Fcntl.read8X 0x44 6 (.sib 7 (some 0) 2 (.d32 0x30a))) :=
  ⟨Fcntl.read8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Fcntl.read8X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202e54 : Site 0x202e54 (Form.move32 0xd8) :=
  ⟨Form.move32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202e56 : Site 0x202e56 (Direct.RandomRun.dec32 0xc8) :=
  ⟨RandomRun.dec32_ok _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202e58 : Site 0x202e58 (Form.lea 0x48 0 (.sib 0 (some 0) 1 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202e5c : Site 0x202e5c (FsRecovery.Fork.incMem32 (.abs (some 0) 3 0x211d60)) :=
  ⟨FsRecovery.Fork.incMem32_ok _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Fork.incMem32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip202e63 : Site 0x202e63 (Direct.FsRecovery.Form16.read16 0 (.sib 7 (some 2) 2 (.d32 0x308))) :=
  ⟨FsRecovery.Form16.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.FsRecovery.Form16.read16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202e6b : Site 0x202e6b (Direct.PrepMap.test32 0xc0) :=
  ⟨PrepMap.test32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202e6d : Site 0x202e6d (Form.jcc 4 0x27) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202e6f : Site 0x202e6f (Form.legacyStoreImm16 (.sib 7 (some 2) 2 (.d32 0x308)) 0) :=
  ⟨Form.legacyStoreImm16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.legacyStoreImm16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202e79 : Site 0x202e79 (Form.legacyStoreImm8 (.sib 7 (some 2) 2 (.d32 0x30a)) 0) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.legacyStoreImm8_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202e81 : Site 0x202e81 (Direct.RandomRun.dec32 0xc8) :=
  ⟨RandomRun.dec32_ok _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202e83 : Site 0x202e83 (Form.move 0x49 0xff) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202e86 : Site 0x202e86 (Form.move32 0xc7) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202e88 : Site 0x202e88 (Form.move 0x49 0xd4) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202e8b : Site 0x202e8b (Form.call 0xfffff350) :=
  ⟨Form.call_ok _,
    Form.call_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip202e90 : Site 0x202e90 (Form.move 0x4c 0xff) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202e93 : Site 0x202e93 (Form.move 0x4c 0xe2) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202e96 : Site 0x202e96 (andR14) :=
  ⟨andR14_ok,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202e9a : Site 0x202e9a (RoleLoader.store16 3 (.sib 7 (some 2) 2 (.d32 0x308))) :=
  ⟨RoleLoader.store16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    RoleLoader.store16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202ea2 : Site 0x202ea2 (Form.store8X 0x44 6 (.sib 7 (some 2) 2 (.d32 0x30a))) :=
  ⟨Form.store8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store8X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202eaa : Site 0x202eaa (Form.move 0x48 0xd0) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202ead : Site 0x202ead (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202eae : Site 0x202eae (Form.popX 0x41 0x5c) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202eb0 : Site 0x202eb0 (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202eb2 : Site 0x202eb2 (Form.popX 0x41 0x5f) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202eb4 : Site 0x202eb4 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202eb5 : Site 0x202eb5 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
