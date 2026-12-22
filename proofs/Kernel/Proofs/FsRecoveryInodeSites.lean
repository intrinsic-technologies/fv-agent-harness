import Kernel.Proofs.FsRecoveryInodeForms
import Kernel.Proofs.ProcessRunGuard
import Kernel.Proofs.PrepMapRegs
import Kernel.Proofs.RandomRunDec
import Kernel.Proofs.FsRecoveryForkWrites

namespace Kernel.Proofs.Direct.FsRecovery.Inode
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip2032e0 : Site 0x2032e0 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2032e1 : Site 0x2032e1 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2032e4 : Site 0x2032e4 (PrepMap.test32 0xff) :=
  ⟨PrepMap.test32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2032e6 : Site 0x2032e6 (Form.jcc 4 0x1f) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2032e8 : Site 0x2032e8 (Form.move32 0xf8) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2032ea : Site 0x2032ea (Form.mulImm32 0x48 0xc0 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2032f1 : Site 0x2032f1 (Form.lea 0x48 2 (.base 0 (.d32 0x222ae0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2032f8 : Site 0x2032f8 (Form.cmpMem8 0x48 (.base 2 .none) 0) :=
  ⟨Form.cmpMem8_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2032fc : Site 0x2032fc (Form.jcc 4 9) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2032fe : Site 0x2032fe (ProcessRun.cmpDword (.base 0 (.d32 0x222afc)) 0) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    ProcessRun.cmpDword_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203305 : Site 0x203305 (Form.jcc 4 2) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203307 : Site 0x203307 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203308 : Site 0x203308 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip203309 : Site 0x203309 (ProcessRun.cmpDword (.base 0 (.d32 0x222b00)) 0) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    ProcessRun.cmpDword_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203310 : Site 0x203310 (Form.jcc 5 0xf5) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203312 : Site 0x203312 (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203314 : Site 0x203314 (Form.jmp8 0x16) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203320 : Site 0x203320 (Form.inc64 0x48 0xc6) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203323 : Site 0x203323 (Form.cmpImm32 0x48 0xfe 0x800) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20332a : Site 0x20332a (Form.jcc 4 0x2f) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20332c : Site 0x20332c (Form.load32 1 (.sib 0 (some 6) 2 (.d32 0x222b48))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203333 : Site 0x203333 (PrepMap.test32 0xc9) :=
  ⟨PrepMap.test32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203335 : Site 0x203335 (Form.jcc 4 0xe9) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203337 : Site 0x203337 (RandomRun.dec32 0xc9) :=
  ⟨RandomRun.dec32_ok _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203339 : Site 0x203339 (Form.signed32 0x48 0xc7 0xfffffffe) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203340 : Site 0x203340 (rolCL 0x48 0xc7) :=
  ⟨rolCL_ok _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203343 : Site 0x203343 (shr32 0xe9 6) :=
  ⟨shr32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203346 : Site 0x203346 (andMem64 0x48 7 (.abs (some 1) 3 0x429300)) :=
  ⟨andMem64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    andMem64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20334e : Site 0x20334e (Fork.storeImm32 (.sib 0 (some 6) 2 (.d32 0x222b48)) 0) :=
  ⟨Fork.storeImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Fork.storeImm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203359 : Site 0x203359 (Form.jmp8 0xc5) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20335b : Site 0x20335b (Form.storeImm 0x48 (.base 0 (.d32 0x222ae8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203366 : Site 0x203366 (Form.storeImm 0x48 (.base 2 .none) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20336d : Site 0x20336d (Fork.storeImm32 (.base 0 (.d32 0x222af0)) 0) :=
  ⟨Fork.storeImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Fork.storeImm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203377 : Site 0x203377 (storeImm8 (.base 0 (.d32 0x222b08)) 0) :=
  ⟨storeImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    storeImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20337e : Site 0x20337e (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20337f : Site 0x20337f (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.FsRecovery.Inode
