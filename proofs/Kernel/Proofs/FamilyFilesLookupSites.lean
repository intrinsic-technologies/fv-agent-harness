import Kernel.Proofs.FamilyPathsResolveSites

namespace Kernel.Proofs.Direct.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def cmp16Imm (m : UInt8) (v : BitVec 8) : Form :=
  Form.flagOp (0x66 :: 0x83 :: m :: immBytes 8 v) 0 fun x _ =>
    cmpSpec ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 16) (v.signExtend 16)

theorem cmp16Imm_ok (m : UInt8) (v : BitVec 8) (hm : modrmMod m = 3) (hu : modrmReg m = 7) :
    Verified (cmp16Imm m v) := by
  apply Form.flagOp_ok
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.cmp_r16_imm8_step s h m v hm hu hc lo

end Kernel.Proofs.Direct.FsRun.FamilyFiles

namespace Kernel.Proofs.Direct.SlotModel
set_option maxHeartbeats 2200000
slot_rule FsRun.FamilyFiles.cmp16Imm_ok
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

theorem ip202c00 : Site 0x202c00 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202c01 : Site 0x202c01 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202c04 : Site 0x202c04 (Form.pushX 0x41 0x57) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202c06 : Site 0x202c06 (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202c08 : Site 0x202c08 (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202c09 : Site 0x202c09 (Form.subImm8 0x48 0xec 0x28) :=
  ⟨Form.subImm8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202c0d : Site 0x202c0d (Form.move 0x48 0xd3) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202c10 : Site 0x202c10 (Form.signed32 0x48 0xc0 0xfffffff7) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202c17 : Site 0x202c17 (Form.compare8 0x48 0xfe 31) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202c1b : Site 0x202c1b (Form.jcc 7 0x14) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202c1d : Site 0x202c1d (FsRecovery.Form16.read16 1 (.sib 7 (some 6) 2 (.d32 0x308))) :=
  ⟨FsRecovery.Form16.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Form16.read16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202c25 : Site 0x202c25 (PrepMap.lea32 2 (.base 1 (.d32 0xffffff7f))) :=
  ⟨PrepMap.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202c2b : Site 0x202c2b (FsRun.FamilyFiles.cmp16Imm 0xfa 0x80) :=
  ⟨FsRun.FamilyFiles.cmp16Imm_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip202c2f : Site 0x202c2f (Form.jcc 3 0x08) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202c31 : Site 0x202c31 (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202c33 : Site 0x202c33 (Form.test8 0xc9) :=
  ⟨Form.test8_ok _ rfl, Form.test8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202c35 : Site 0x202c35 (Form.jcc 5 0x18) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202c37 : Site 0x202c37 (Form.jmp8 0x73) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202cac : Site 0x202cac (Form.add8 0x48 0xc4 0x28) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202cb0 : Site 0x202cb0 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202cb1 : Site 0x202cb1 (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202cb3 : Site 0x202cb3 (Form.popX 0x41 0x5f) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202cb5 : Site 0x202cb5 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202cb6 : Site 0x202cb6 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip2020e0 : Site 0x2020e0 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2020e1 : Site 0x2020e1 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2020e4 : Site 0x2020e4 (Form.signed32 0x48 0xc0 0xfffffff7) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2020eb : Site 0x2020eb (Form.compare8 0x48 0xfe 31) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2020ef : Site 0x2020ef (Form.jcc 7 0x27) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2020f1 : Site 0x2020f1 (FsRecovery.Form16.read16 1 (.sib 7 (some 6) 2 (.d32 0x308))) :=
  ⟨FsRecovery.Form16.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Form16.read16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2020f9 : Site 0x2020f9 (PrepMap.lea32 6 (.base 1 (.d32 0xffffff7f))) :=
  ⟨PrepMap.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2020ff : Site 0x2020ff (FsRun.FamilyFiles.cmp16Imm 0xfe 0x80) :=
  ⟨FsRun.FamilyFiles.cmp16Imm_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip202103 : Site 0x202103 (Form.jcc 2 0x13) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202105 : Site 0x202105 (Direct.RandomRun.dec32 0xc9) :=
  ⟨RandomRun.dec32_ok _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202107 : Site 0x202107 (Form.lea 0x48 0 (.sib 1 (some 1) 1 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20210b : Site 0x20210b (Form.lea 0x48 0 (.abs (some 0) 3 0x211d60)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202113 : Site 0x202113 (Form.store64 0x48 0 (.base 2 .none)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.store64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202116 : Site 0x202116 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202118 : Site 0x202118 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202119 : Site 0x202119 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip2043bd : Site 0x2043bd (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2043be : Site 0x2043be (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2043c1 : Site 0x2043c1 (Form.pushX 0x41 0x57) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2043c3 : Site 0x2043c3 (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2043c5 : Site 0x2043c5 (Form.pushX 0x41 0x55) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2043c7 : Site 0x2043c7 (Form.pushX 0x41 0x54) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2043c9 : Site 0x2043c9 (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2043ca : Site 0x2043ca (Form.subImm8 0x48 0xec 0x28) :=
  ⟨Form.subImm8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2043ce : Site 0x2043ce (Form.move 0x49 0xcf) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2043d1 : Site 0x2043d1 (Form.store64 0x48 2 (.base 5 (.d8 0xc0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.store64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2043d5 : Site 0x2043d5 (Form.lea 0x48 2 (.base 5 (.d8 0xd0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2043d9 : Site 0x2043d9 (Form.move 0x48 0xfb) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2043dc : Site 0x2043dc (Form.call 0xffffdcff) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2043e1 : Site 0x2043e1 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2043e4 : Site 0x2043e4 (Form.jcc32 5 0x1ea) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2043ea : Site 0x2043ea (Form.load64 0x48 1 (.base 5 (.d8 0xd0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.load64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2043ee : Site 0x2043ee (Form.signed32 0x48 0xc0 0xffffffec) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2043f5 : Site 0x2043f5 (Direct.ProcessRun.cmpDword (.base 1 (.d8 4)) 2) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.ProcessRun.cmpDword_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2043f9 : Site 0x2043f9 (Form.jcc32 5 0x1d5) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2043ff : Site 0x2043ff (Form.signed32 0x48 0xc0 0xffffffea) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204406 : Site 0x204406 (Form.compare8 0x49 0xff 0x48) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20440a : Site 0x20440a (Form.jcc32 2 0x1c4) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2045d4 : Site 0x2045d4 (Form.add8 0x48 0xc4 0x28) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2045d8 : Site 0x2045d8 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2045d9 : Site 0x2045d9 (Form.popX 0x41 0x5c) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2045db : Site 0x2045db (Form.popX 0x41 0x5d) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2045dd : Site 0x2045dd (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2045df : Site 0x2045df (Form.popX 0x41 0x5f) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2045e1 : Site 0x2045e1 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2045e2 : Site 0x2045e2 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
