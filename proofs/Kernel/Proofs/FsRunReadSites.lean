import Kernel.Proofs.FsRecoverySlotForms
import Kernel.Proofs.UserMapRunSlotRegs
import Kernel.Proofs.ScheduleRunMode
import Kernel.Proofs.NanoTimeSlotForms
import Kernel.Proofs.IngressRunLogic

namespace Kernel.Proofs.Direct.SlotModel
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

namespace FsRun.Read

theorem ip203380 : Site 0x203380 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203381 : Site 0x203381 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203384 : Site 0x203384 (Form.pushX 0x41 0x57) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203386 : Site 0x203386 (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203388 : Site 0x203388 (Form.pushX 0x41 0x55) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20338a : Site 0x20338a (Form.pushX 0x41 0x54) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20338c : Site 0x20338c (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20338d : Site 0x20338d (Form.push 0x50) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20338e : Site 0x20338e (Form.store64 0x48 2 (.base 5 (.d8 0xd0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203392 : Site 0x203392 (Form.move32 0xf8) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203394 : Site 0x203394 (Form.mulImm32 0x4c 0xe8 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20339b : Site 0x20339b (Form.load64 0x49 0 (.base 13 (.d32 0x222ae8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2033a2 : Site 0x2033a2 (Direct.UserMap.sub64 0x48 0xf0) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2033a5 : Site 0x2033a5 (Form.jcc32 6 0xa4) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2033ab : Site 0x2033ab (Form.move 0x48 0xcb) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2033ae : Site 0x2033ae (Form.cmp64 0x48 0xc8) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2033b1 : Site 0x2033b1 (Form.cmov64 0x48 2 0xd8) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2033b5 : Site 0x2033b5 (Form.test64 0x48 0xdb) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2033b8 : Site 0x2033b8 (Form.jcc32 4 0x93) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2033be : Site 0x2033be (Form.move 0x49 0xf7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2033c1 : Site 0x2033c1 (Direct.PrepCert.Form.xor32X 0x45 0xf6) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2033c4 : Site 0x2033c4 (Form.jmp8 0x45) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2033d0 : Site 0x2033d0 (Direct.RandomRun.dec32 0xc9) :=
  ⟨RandomRun.dec32_ok _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2033d2 : Site 0x2033d2 (Form.shl64 0x48 0xe1 0xc) :=
  ⟨Form.shl64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.shl64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2033d6 : Site 0x2033d6 (Direct.Form.addLoad64 0x48 1 (.rip 0x9c23)) :=
  ⟨Form.addLoad64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,Direct.Form.addLoad64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2033dd : Site 0x2033dd (Form.move 0x48 0xca) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2033e0 : Site 0x2033e0 (Form.shr64 0x48 0xea 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2033e4 : Site 0x2033e4 (Form.imm64 0x48 0xbe 0xffff800000000000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2033ee : Site 0x2033ee (Form.add64 0x48 0xce) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2033f1 : Site 0x2033f1 (Form.test64 0x48 0xd2) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2033f4 : Site 0x2033f4 (Form.cmov64 0x48 4 0xf1) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2033f8 : Site 0x2033f8 (Form.add64 0x48 0xc6) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2033fb : Site 0x2033fb (Form.move 0x4c 0xe2) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2033fe : Site 0x2033fe (Form.call 0x3a5d) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203403 : Site 0x203403 (Form.add64 0x4d 0xe6) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203406 : Site 0x203406 (Form.cmp64 0x49 0xde) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203409 : Site 0x203409 (Form.jcc 3 0x46) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20340b : Site 0x20340b (Form.lea 0x4b 1 (.sib 14 (some 15) 0 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20340f : Site 0x20340f (Form.move32 0xc8) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203411 : Site 0x203411 (Direct.PrepPci.andEax 0xfff) :=
  ⟨PrepPci.andEax_ok _,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip203416 : Site 0x203416 (Form.imm32 0xba 0x1000) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20341b : Site 0x20341b (Direct.UserMap.sub64 0x48 0xc2) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20341e : Site 0x20341e (Form.move 0x49 0xdc) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203421 : Site 0x203421 (Direct.UserMap.sub64 0x4d 0xf4) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip203424 : Site 0x203424 (Form.cmp64 0x4c 0xe2) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203427 : Site 0x203427 (Form.cmov64 0x4c 2 0xe2) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20342b : Site 0x20342b (Form.shr64 0x48 0xe9 0xc) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20342f : Site 0x20342f (Direct.RandomRun.load32X 0x41 1 (.sib 13 (some 1) 2 (.d32 0x222b48))) :=
  ⟨RandomRun.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,Direct.RandomRun.load32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip203437 : Site 0x203437 (Form.load64 0x48 2 (.base 5 (.d8 0xd0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20343b : Site 0x20343b (Form.lea 0x4a 7 (.sib 2 (some 14) 0 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203441 : Site 0x203441 (Form.jcc 5 0x8d) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203443 : Site 0x203443 (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203445 : Site 0x203445 (Form.move 0x4c 0xe2) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203448 : Site 0x203448 (Form.call 0x3aa3) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20344d : Site 0x20344d (Form.jmp8 0xb4) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20344f : Site 0x20344f (Form.xor32 0xdb) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203451 : Site 0x203451 (Form.move 0x48 0xd8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203454 : Site 0x203454 (Form.add8 0x48 0xc4 8) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203458 : Site 0x203458 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203459 : Site 0x203459 (Form.popX 0x41 0x5c) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20345b : Site 0x20345b (Form.popX 0x41 0x5d) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20345d : Site 0x20345d (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20345f : Site 0x20345f (Form.popX 0x41 0x5f) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203461 : Site 0x203461 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203462 : Site 0x203462 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

end FsRun.Read
end Kernel.Proofs.Direct.SlotModel
