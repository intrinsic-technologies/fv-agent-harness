import Kernel.Proofs.DwordCompareWriteSites
import Kernel.Proofs.ColdGuardSlotFcntlSites
import Kernel.Proofs.WordCompareRegs
import Kernel.Proofs.GprFamilyRegs
import Kernel.Proofs.LoaderBoundaryPid

namespace Kernel.Proofs.Direct.SlotModel
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
slot_rule Form.xor64_ok
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.SysSeek.Body
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip202b30 : Site 0x202b30 (Form.signed32 0x48 0xc0 0xfffffff7) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202b37 : Site 0x202b37 (Form.compare8 0x48 0xfe 0x1f) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202b3b : Site 0x202b3b (Form.jcc 7 0x14) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202b3d : Site 0x202b3d (Direct.FsRecovery.Form16.read16 6 (.sib 7 (some 6) 2 (.d32 0x308))) :=
  ⟨FsRecovery.Form16.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Direct.FsRecovery.Form16.read16_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202b45 : Site 0x202b45 (Direct.PrepMap.lea32 7 (.base 6 (.d32 0xffffff7f))) :=
  ⟨PrepMap.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202b4f : Site 0x202b4f (Form.jcc 3 8) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202b51 : Site 0x202b51 (Form.xor32 0xff) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202b53 : Site 0x202b53 (PrepCert.Form.testBytesX 0x40 0xff) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.testBytesX_raw _ _ (by unfold RexPrefix; decide) rfl), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202b56 : Site 0x202b56 (Form.jcc 5 0x19) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202b58 : Site 0x202b58 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip202b59 : Site 0x202b59 (Direct.RandomRun.dec32 0xce) :=
  ⟨RandomRun.dec32_ok _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202b5b : Site 0x202b5b (Form.lea 0x48 0 (.sib 6 (some 6) 1 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202b5f : Site 0x202b5f (Form.lea 0x48 6 (.abs (some 0) 3 0x211d60)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202b67 : Site 0x202b67 (PrepCert.Form.immByteX 0x40 0xb7 1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.immByteX_raw _ _ _ (by unfold RexPrefix; decide) (by decide)), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202b6a : Site 0x202b6a (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202b6c : Site 0x202b6c (PrepCert.Form.testBytesX 0x40 0xff) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.testBytesX_raw _ _ (by unfold RexPrefix; decide) rfl), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202b6f : Site 0x202b6f (Form.jcc 4 0xe7) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202b71 : Site 0x202b71 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202b72 : Site 0x202b72 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202b75 : Site 0x202b75 (Form.load32 7 (.base 6 (.d8 4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202b78 : Site 0x202b78 (Form.cmp32 0xff 1) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202b7b : Site 0x202b7b (Form.jcc 4 0x1a) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202b7d : Site 0x202b7d (Form.signed32 0x48 0xc0 0xffffffe3) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202b84 : Site 0x202b84 (Form.cmp32 0xff 2) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202b87 : Site 0x202b87 (Form.jcc 5 0xc) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202b89 : Site 0x202b89 (Form.signed32 0x48 0xc0 0xffffffea) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202b90 : Site 0x202b90 (Form.or64 0x48 0xd1) :=
  ⟨Form.or64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.or64_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202b93 : Site 0x202b93 (Form.jcc 4 0x20) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202b95 : Site 0x202b95 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202b96 : Site 0x202b96 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip202b97 : Site 0x202b97 (Form.signed32 0x48 0xc0 0xffffffea) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202b9e : Site 0x202b9e (Form.test64 0x48 0xc9) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202ba1 : Site 0x202ba1 (Form.jcc 4 0x2a) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202ba3 : Site 0x202ba3 (Form.compare8 0x48 0xf9 2) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202ba7 : Site 0x202ba7 (Form.jcc 4 0x10) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202ba9 : Site 0x202ba9 (Form.compare8 0x48 0xf9 1) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202bad : Site 0x202bad (Form.jcc 5 0xe6) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202baf : Site 0x202baf (Form.lea 0x48 1 (.base 6 (.d8 0x10))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202bb3 : Site 0x202bb3 (Form.jmp8 0x15) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202bb5 : Site 0x202bb5 (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202bb7 : Site 0x202bb7 (Form.jmp8 0x39) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202bb9 : Site 0x202bb9 (Form.load32 1 (.base 6 (.d8 8))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202bbc : Site 0x202bbc (Form.mulImm32 0x48 0xc9 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202bc3 : Site 0x202bc3 (Form.lea 0x48 1 (.base 1 (.d32 0x222ae8))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202bca : Site 0x202bca (Form.load64 0x48 1 (.base 1 .none)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202bcd : Site 0x202bcd (Form.test64 0x48 0xd2) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202bd0 : Site 0x202bd0 (Direct.PrepCert.Form.setByteX 0x40 0xf 0xc7) :=
  ⟨PrepParams.RegStep.direct (Direct.PrepCert.Form.setByteX_raw _ _ _ (by unfold RexPrefix; decide) rfl), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202bd4 : Site 0x202bd4 (Form.imm64 0x49 0xb8 0x7fffffffffffffff) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202bde : Site 0x202bde (Form.xor64 0x49 0xd0) :=
  ⟨Form.xor64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.xor64_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202be1 : Site 0x202be1 (Form.cmp64 0x4c 0xc1) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202be4 : Site 0x202be4 (Direct.PrepCert.Form.setByteX 0x41 0xf 0xc0) :=
  ⟨PrepParams.RegStep.direct (Direct.PrepCert.Form.setByteX_raw _ _ _ (by unfold RexPrefix; decide) rfl), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202be8 : Site 0x202be8 (PrepCert.Form.testBytesX 0x44 0xc7) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.testBytesX_raw _ _ (by unfold RexPrefix; decide) rfl), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202beb : Site 0x202beb (Form.jcc 5 0xa8) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202bed : Site 0x202bed (Form.add64 0x48 0xd1) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202bf0 : Site 0x202bf0 (Form.jcc 8 0xa3) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202bf2 : Site 0x202bf2 (Form.store64 0x48 1 (.base 6 (.d8 0x10))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202bf6 : Site 0x202bf6 (Form.move 0x48 0xc8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202bf9 : Site 0x202bf9 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202bfa : Site 0x202bfa (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.SysSeek.Body
