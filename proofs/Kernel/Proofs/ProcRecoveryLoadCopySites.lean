import Kernel.Proofs.DirectExtra
import Kernel.Proofs.PrepMapBytes
import Kernel.Proofs.ProcessRunGuard
import Kernel.Proofs.NanoTimeSysForms
import Kernel.Proofs.UserMapRunRegs

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip206415 : Site 0x206415 (Form.load64 0x48 0 (.base 5 (.d8 0xa8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206419 : Site 0x206419 (Form.lea 0x49 6 (.sib 15 (some 0) 0 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20641d : Site 0x20641d (Form.load64 0x48 7 (.base 5 (.d8 0xc8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206421 : Site 0x206421 (Form.load64 0x48 0 (.base 7 (.d8 0x10))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206425 : Site 0x206425 (UserMap.sub64 0x48 0xf0) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip206428 : Site 0x206428 (PrepCert.Form.setByte 2 0xc1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.setByte_raw 2 0xc1 rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20642b : Site 0x20642b (Form.cmp64 0x48 0xd8) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20642e : Site 0x20642e (PrepCert.Form.setByte 2 0xc0) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.setByte_raw 2 0xc0 rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip206431 : Site 0x206431 (PrepCert.Form.orBytes 0xc8) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.orBytes_raw 0xc8 rfl (by decide) (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip206433 : Site 0x206433 (ProcessRun.cmpDword (.base 7 .none) 0) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    ProcessRun.cmpDword_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip206436 : Site 0x206436 (Form.jcc 4 0x47) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206438 : Site 0x206438 (PrepCert.Form.testBytes 0xc0) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.testBytes_raw 0xc0 rfl (by decide) (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20643a : Site 0x20643a (Form.jcc 5 0x18) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20643c : Site 0x20643c (Form.load64 0x48 0 (.base 5 (.d8 0xc8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206440 : Site 0x206440 (Form.load32 7 (.base 0 (.d8 4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206443 : Site 0x206443 (Form.move 0x48 0xd9) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206446 : Site 0x206446 (Form.call 0xffffcf35) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20644b : Site 0x20644b (Form.cmp64 0x48 0xd8) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20644e : Site 0x20644e (Form.jcc32 4 0xffffff45) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206454 : Site 0x206454 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206456 : Site 0x206456 (Form.storeImm 0x48 (.base 5 (.d8 0xd0)) 0xfffffff8) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20645e : Site 0x20645e (Form.jmp32 0xffffff3b) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206470 : Site 0x206470 (Form.storeImm 0x48 (.base 5 (.d8 0xd0)) 0xfffffff2) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206478 : Site 0x206478 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20647a : Site 0x20647a (Form.jmp32 0xffffff1f) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20647f : Site 0x20647f (PrepCert.Form.testBytes 0xc0) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.testBytes_raw 0xc0 rfl (by decide) (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip206481 : Site 0x206481 (Form.jcc 4 0xa) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206483 : Site 0x206483 (Form.storeImm 0x48 (.base 5 (.d8 0xd0)) 0xfffffff8) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20648b : Site 0x20648b (Form.jmp8 0xeb) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20648d : Site 0x20648d (Form.load64 0x48 0 (.base 5 (.d8 0xc8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206491 : Site 0x206491 (Form.addLoad64 0x48 6 (.base 0 (.d8 8))) :=
  ⟨Form.addLoad64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.addLoad64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip206495 : Site 0x206495 (Form.move 0x48 0xf1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206498 : Site 0x206498 (Form.shr64 0x48 0xe9 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20649c : Site 0x20649c (Form.imm64 0x48 0xb8 0xffff800000000000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2064a6 : Site 0x2064a6 (Form.add64 0x48 0xf0) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2064a9 : Site 0x2064a9 (Form.test64 0x48 0xc9) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2064ac : Site 0x2064ac (Form.cmov64 0x48 4 0xc6) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2064b0 : Site 0x2064b0 (Form.move 0x48 0xd7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2064b3 : Site 0x2064b3 (Form.move 0x48 0xc6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2064b6 : Site 0x2064b6 (Form.move 0x48 0xda) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2064b9 : Site 0x2064b9 (Form.call 0x9a2) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2064be : Site 0x2064be (Form.jmp32 0xfffffed6) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.ProcRecovery.Load
