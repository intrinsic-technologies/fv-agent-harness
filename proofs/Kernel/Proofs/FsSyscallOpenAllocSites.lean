import Kernel.Proofs.FamilyPathsResolveSites

namespace Kernel.Proofs.Direct.FsRun.OpenAlloc
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

theorem ip203b60 : Site 0x203b60 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203b61 : Site 0x203b61 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203b64 : Site 0x203b64 (Form.pushX 0x41 0x57) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203b66 : Site 0x203b66 (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203b68 : Site 0x203b68 (Form.pushX 0x41 0x55) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203b6a : Site 0x203b6a (Form.pushX 0x41 0x54) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203b6c : Site 0x203b6c (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203b6d : Site 0x203b6d (Form.subImm8 0x48 0xec 0x18) :=
  ⟨Form.subImm8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203b71 : Site 0x203b71 (Form.store32 1 (.base 5 (.d8 0xcc))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203b74 : Site 0x203b74 (Form.store32 2 (.base 5 (.d8 0xd0))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203b77 : Site 0x203b77 (Form.store32 7 (.base 5 (.d8 0xd4))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203b7a : Site 0x203b7a (Form.signed32 0x48 0xc0 0xffffffe4) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203b81 : Site 0x203b81 (Form.cmpMem8 0x48 (.rip 0x225757) 0xff) :=
  ⟨Form.cmpMem8_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203b89 : Site 0x203b89 (Form.jcc32 4 0xcc) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203b8f : Site 0x203b8f (Form.move 0x49 0xf4) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203b92 : Site 0x203b92 (Form.imm32X 0x41 0xbe 1) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203b98 : Site 0x203b98 (Form.imm32X 0x41 0xbf 0x224b70) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203b9e : Site 0x203b9e (Form.nop2) :=
  ⟨Form.nop2_ok, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203ba0 : Site 0x203ba0 (Form.mulImm32 0x49 0xde 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203ba7 : Site 0x203ba7 (Form.load64 0x4c 5 (.base 3 (.d32 0x222ae0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203bae : Site 0x203bae (Form.test64 0x4d 0xed) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203bb1 : Site 0x203bb1 (Form.jcc32 5 0x81) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203bb7 : Site 0x203bb7 (Form.lea 0x48 7 (.base 3 (.d32 0x222ae0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203bbe : Site 0x203bbe (Form.store64 0x48 7 (.base 5 (.d8 0xc0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203bc2 : Site 0x203bc2 (Form.imm32 0xba 0x2068) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203bc7 : Site 0x203bc7 (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203bc9 : Site 0x203bc9 (Form.call 0x3322) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203bce : Site 0x203bce (Form.load64 0x48 0 (.rip 0x22570b)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203bd5 : Site 0x203bd5 (Form.load64 0x48 1 (.base 5 (.d8 0xc0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203bd9 : Site 0x203bd9 (Form.store64 0x48 0 (.base 1 .none)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203bdc : Site 0x203bdc (Form.inc64 0x48 0xc0) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203bdf : Site 0x203bdf (Form.store64 0x48 0 (.rip 0x2256fa)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203be6 : Site 0x203be6 (Form.load32 0 (.base 5 (.d8 0xd0))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203be9 : Site 0x203be9 (Form.store32 0 (.base 3 (.d32 0x222af0))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203bef : Site 0x203bef (Form.load32 0 (.base 5 (.d8 0xcc))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203bf2 : Site 0x203bf2 (Form.store32 0 (.base 3 (.d32 0x222af4))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203bf8 : Site 0x203bf8 (Form.load32 0 (.base 5 (.d8 0xd4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203bfb : Site 0x203bfb (Form.store32 0 (.base 3 (.d32 0x222af8))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203c01 : Site 0x203c01 (Form.legacyStoreImm32 (.base 3 (.d32 0x222afc)) 1) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203c0b : Site 0x203c0b (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203c0d : Site 0x203c0d (Form.nop [] (.base 0 .none)) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203c10 : Site 0x203c10 (Form.read8X 0x41 1 (.sib 12 (some 0) 0 .none)) :=
  ⟨Form.read8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.read8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203c15 : Site 0x203c15 (Form.test8 0xc9) :=
  ⟨Form.test8_ok _ rfl, Form.test8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203c17 : Site 0x203c17 (Form.jcc 4 0x12) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203c19 : Site 0x203c19 (Form.store8X 0x41 1 (.sib 15 (some 0) 0 .none)) :=
  ⟨Form.store8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203c1d : Site 0x203c1d (Form.inc64 0x48 0xc0) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203c20 : Site 0x203c20 (Form.compare8 0x48 0xf8 0x3c) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203c24 : Site 0x203c24 (Form.jcc 5 0xea) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203c26 : Site 0x203c26 (Form.imm32 0xb8 0x3c) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203c2b : Site 0x203c2b (Form.move32 0xc0) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203c2d : Site 0x203c2d (Form.legacyStoreImm8 (.sib 3 (some 0) 0 (.d32 0x222b08)) 0) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203c35 : Site 0x203c35 (Form.move 0x4c 0xf0) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203c38 : Site 0x203c38 (Form.test64 0x4d 0xed) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203c3b : Site 0x203c3b (Form.jcc 4 0x1e) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203c3d : Site 0x203c3d (Form.inc64 0x49 0xc6) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203c40 : Site 0x203c40 (Form.addImm32 0x49 0xc7 0x2068) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203c47 : Site 0x203c47 (Form.cmpImm32 0x49 0xfe 0x100) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203c4e : Site 0x203c4e (Form.jcc32 5 0xffffff4c) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203c54 : Site 0x203c54 (Form.signed32 0x48 0xc0 0xffffffe4) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203c5b : Site 0x203c5b (Form.add8 0x48 0xc4 0x18) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203c5f : Site 0x203c5f (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203c60 : Site 0x203c60 (Form.popX 0x41 0x5c) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203c62 : Site 0x203c62 (Form.popX 0x41 0x5d) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203c64 : Site 0x203c64 (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203c66 : Site 0x203c66 (Form.popX 0x41 0x5f) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203c68 : Site 0x203c68 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203c69 : Site 0x203c69 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.FsRun.OpenAlloc

namespace Kernel.Proofs.Direct.SlotModel
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
slot_rule FsRun.OpenAlloc.ip203b60
slot_rule FsRun.OpenAlloc.ip203b61
slot_rule FsRun.OpenAlloc.ip203b64
slot_rule FsRun.OpenAlloc.ip203b66
slot_rule FsRun.OpenAlloc.ip203b68
slot_rule FsRun.OpenAlloc.ip203b6a
slot_rule FsRun.OpenAlloc.ip203b6c
slot_rule FsRun.OpenAlloc.ip203b6d
slot_rule FsRun.OpenAlloc.ip203b71
slot_rule FsRun.OpenAlloc.ip203b74
slot_rule FsRun.OpenAlloc.ip203b77
slot_rule FsRun.OpenAlloc.ip203b7a
slot_rule FsRun.OpenAlloc.ip203b81
slot_rule FsRun.OpenAlloc.ip203b89
slot_rule FsRun.OpenAlloc.ip203b8f
slot_rule FsRun.OpenAlloc.ip203b92
slot_rule FsRun.OpenAlloc.ip203b98
slot_rule FsRun.OpenAlloc.ip203b9e
slot_rule FsRun.OpenAlloc.ip203ba0
slot_rule FsRun.OpenAlloc.ip203ba7
slot_rule FsRun.OpenAlloc.ip203bae
slot_rule FsRun.OpenAlloc.ip203bb1
slot_rule FsRun.OpenAlloc.ip203bb7
slot_rule FsRun.OpenAlloc.ip203bbe
slot_rule FsRun.OpenAlloc.ip203bc2
slot_rule FsRun.OpenAlloc.ip203bc7
slot_rule FsRun.OpenAlloc.ip203bc9
slot_rule FsRun.OpenAlloc.ip203bce
slot_rule FsRun.OpenAlloc.ip203bd5
slot_rule FsRun.OpenAlloc.ip203bd9
slot_rule FsRun.OpenAlloc.ip203bdc
slot_rule FsRun.OpenAlloc.ip203bdf
slot_rule FsRun.OpenAlloc.ip203be6
slot_rule FsRun.OpenAlloc.ip203be9
slot_rule FsRun.OpenAlloc.ip203bef
slot_rule FsRun.OpenAlloc.ip203bf2
slot_rule FsRun.OpenAlloc.ip203bf8
slot_rule FsRun.OpenAlloc.ip203bfb
slot_rule FsRun.OpenAlloc.ip203c01
slot_rule FsRun.OpenAlloc.ip203c0b
slot_rule FsRun.OpenAlloc.ip203c0d
slot_rule FsRun.OpenAlloc.ip203c10
slot_rule FsRun.OpenAlloc.ip203c15
slot_rule FsRun.OpenAlloc.ip203c17
slot_rule FsRun.OpenAlloc.ip203c19
slot_rule FsRun.OpenAlloc.ip203c1d
slot_rule FsRun.OpenAlloc.ip203c20
slot_rule FsRun.OpenAlloc.ip203c24
slot_rule FsRun.OpenAlloc.ip203c26
slot_rule FsRun.OpenAlloc.ip203c2b
slot_rule FsRun.OpenAlloc.ip203c2d
slot_rule FsRun.OpenAlloc.ip203c35
slot_rule FsRun.OpenAlloc.ip203c38
slot_rule FsRun.OpenAlloc.ip203c3b
slot_rule FsRun.OpenAlloc.ip203c3d
slot_rule FsRun.OpenAlloc.ip203c40
slot_rule FsRun.OpenAlloc.ip203c47
slot_rule FsRun.OpenAlloc.ip203c4e
slot_rule FsRun.OpenAlloc.ip203c54
slot_rule FsRun.OpenAlloc.ip203c5b
slot_rule FsRun.OpenAlloc.ip203c5f
slot_rule FsRun.OpenAlloc.ip203c60
slot_rule FsRun.OpenAlloc.ip203c62
slot_rule FsRun.OpenAlloc.ip203c64
slot_rule FsRun.OpenAlloc.ip203c66
slot_rule FsRun.OpenAlloc.ip203c68
slot_rule FsRun.OpenAlloc.ip203c69
end Kernel.Proofs.Direct.SlotModel
