import Kernel.Proofs.FsRecoverySlotForms
import Kernel.Proofs.EgressRunSlot
import Kernel.Proofs.ScheduleRunMode
import Kernel.Proofs.DwordCompareSlot
import Kernel.Proofs.WordCompareRex

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip202720 : Site 0x202720 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202721 : Site 0x202721 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202724 : Site 0x202724 (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202726 : Site 0x202726 (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202727 : Site 0x202727 (Form.signed32 0x48 0xc0 0xfffffff7) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20272e : Site 0x20272e (Form.compare8 0x48 0xfe 0x1f) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202732 : Site 0x202732 (Form.jcc 7 0x16) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202734 : Site 0x202734 (Direct.FsRecovery.Form16.read16 6 (.sib 7 (some 6) 2 (.d32 0x308))) :=
  ⟨FsRecovery.Form16.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.FsRecovery.Form16.read16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20274a : Site 0x20274a (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20274c : Site 0x20274c (PrepCert.Form.testBytesX 0x40 0xf6) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.testBytesX_raw _ _ (by unfold RexPrefix; decide) rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20274f : Site 0x20274f (Form.jcc 5 0x21) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202751 : Site 0x202751 (Form.jmp32 0x163) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202756 : Site 0x202756 (Direct.RandomRun.dec32 0xce) :=
  ⟨RandomRun.dec32_ok _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202758 : Site 0x202758 (Form.lea 0x48 0 (.sib 6 (some 6) 1 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20275c : Site 0x20275c (Form.lea 0x4c 6 (.abs (some 0) 3 0x211d60)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202764 : Site 0x202764 (PrepCert.Form.immByteX 0x40 0xb6 1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.immByteX_raw _ _ _ (by unfold RexPrefix; decide) (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202767 : Site 0x202767 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202769 : Site 0x202769 (PrepCert.Form.testBytesX 0x40 0xf6) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.testBytesX_raw _ _ (by unfold RexPrefix; decide) rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20276c : Site 0x20276c (Form.jcc32 4 0x147) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202772 : Site 0x202772 (Form.cmpImm32 0x48 0xf9 0x1000) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202779 : Site 0x202779 (Form.imm32 0xbb 0x1000) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20277e : Site 0x20277e (Form.cmov64 0x48 2 0xd9) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202782 : Site 0x202782 (Direct.RandomRun.load32X 0x41 6 (.base 14 (.d8 4))) :=
  ⟨RandomRun.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.RandomRun.load32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202786 : Site 0x202786 (Form.signed32 0x48 0xc0 0xfffffff7) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20278d : Site 0x20278d (Form.cmp32 0xfe 1) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202790 : Site 0x202790 (Form.jcc 4 0x4f) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202792 : Site 0x202792 (Form.cmp32 0xfe 4) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202795 : Site 0x202795 (Form.jcc32 5 0x11e) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20279b : Site 0x20279b (Direct.RandomRun.load32X 0x41 0 (.base 14 (.d8 8))) :=
  ⟨RandomRun.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.RandomRun.load32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20279f : Site 0x20279f (Form.mulImm32 0x4c 0xf0 0x1018) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2027ae : Site 0x2027ae (Form.jcc32 4 0x95) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2027b4 : Site 0x2027b4 (Form.test64 0x48 0xc9) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2027b7 : Site 0x2027b7 (Form.jcc32 4 0x95) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2027bd : Site 0x2027bd (Form.imm32 0xb8 0x1000) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2027c9 : Site 0x2027c9 (Form.cmp64 0x48 0xc3) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2027cc : Site 0x2027cc (Form.jcc32 6 0x84) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2027d2 : Site 0x2027d2 (Form.imm64 0x48 0xb8 0x4000000000000000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2027dc : Site 0x2027dc (Form.jmp32 0xd8) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2027e1 : Site 0x2027e1 (Direct.FsRecovery.Form16.test8 [0x41] (.base 14 (.d8 12)) 3) :=
  ⟨FsRecovery.Form16.test8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.FsRecovery.Form16.test8_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2027e6 : Site 0x2027e6 (Form.jcc32 4 0xcd) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2027ec : Site 0x2027ec (Form.imm32 0xbe 0x629980) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2027f1 : Site 0x2027f1 (Form.move 0x48 0xd9) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2027f4 : Site 0x2027f4 (Form.call 0x3177) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2027f9 : Site 0x2027f9 (Form.move 0x48 0xc1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2027fc : Site 0x2027fc (Form.signed32 0x48 0xc0 0xfffffff2) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202803 : Site 0x202803 (Form.test64 0x48 0xc9) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202806 : Site 0x202806 (Form.jcc32 5 0xad) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20280c : Site 0x20280c (Direct.FsRecovery.Form16.test8 [0x41] (.base 14 (.d8 13)) 4) :=
  ⟨FsRecovery.Form16.test8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.FsRecovery.Form16.test8_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202811 : Site 0x202811 (Form.jcc 4 0x16) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202813 : Site 0x202813 (Direct.RandomRun.load32X 0x41 0 (.base 14 (.d8 8))) :=
  ⟨RandomRun.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.RandomRun.load32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202817 : Site 0x202817 (Form.mulImm32 0x48 0xc0 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20281e : Site 0x20281e (Form.load64 0x48 0 (.base 0 (.d32 0x222ae8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202825 : Site 0x202825 (Form.store64 0x49 0 (.base 14 (.d8 0x10))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202829 : Site 0x202829 (Direct.RandomRun.load32X 0x41 7 (.base 14 (.d8 8))) :=
  ⟨RandomRun.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.RandomRun.load32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20282d : Site 0x20282d (Form.load64 0x49 6 (.base 14 (.d8 0x10))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202831 : Site 0x202831 (Form.imm32 0xba 0x629980) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202836 : Site 0x202836 (Form.move 0x48 0xd9) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202839 : Site 0x202839 (Form.call 0xc32) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20283e : Site 0x20283e (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202841 : Site 0x202841 (Form.jcc 0xe 0x76) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202847 : Site 0x202847 (Form.jmp8 0x70) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202849 : Site 0x202849 (Form.signed32 0x48 0xc0 0xffffffe0) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202850 : Site 0x202850 (Form.jmp8 0x67) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202852 : Site 0x202852 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202854 : Site 0x202854 (Form.jmp8 0x63) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202856 : Site 0x202856 (Form.imm32 0xbe 0x629980) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20285b : Site 0x20285b (Form.move 0x48 0xd9) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20285e : Site 0x20285e (Form.call 0x310d) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202863 : Site 0x202863 (Form.move 0x48 0xc1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202866 : Site 0x202866 (Form.signed32 0x48 0xc0 0xfffffff2) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20286d : Site 0x20286d (Form.test64 0x48 0xc9) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202870 : Site 0x202870 (Form.jcc 5 0x47) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2028b9 : Site 0x2028b9 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2028ba : Site 0x2028ba (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2028bc : Site 0x2028bc (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2028bd : Site 0x2028bd (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
