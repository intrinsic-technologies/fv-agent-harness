import Kernel.Proofs.DirectExtra
import Kernel.Proofs.GprFamilyRegs
import Kernel.Proofs.ImmediateFamily
import Kernel.Proofs.ReadFamily
import Kernel.Proofs.NicExecForms
import Kernel.Proofs.PrepParamsByteRegs
import Kernel.Proofs.FsRecoveryForkWrites

namespace Kernel.Proofs.Direct.ProcessRun.ExecPre
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip20199e : Site 0x20199e (Form.move 0x49 0xcd) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2019a1 : Site 0x2019a1 (Form.move 0x49 0xd4) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2019a4 : Site 0x2019a4 (Form.move 0x48 0xfb) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2019a7 : Site 0x2019a7 (Form.lea 0x48 2 (.base 5 (.d8 0xcc))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2019ab : Site 0x2019ab (Form.call 0x3660) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2019b0 : Site 0x2019b0 (Form.move 0x49 0xc7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2019b3 : Site 0x2019b3 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2019b6 : Site 0x2019b6 (Form.jcc32 5 0x112) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2019bc : Site 0x2019bc (Form.storeImm 0x48 (.rip 0xf151) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2019c7 : Site 0x2019c7 (Form.legacyStoreImm32 (.rip 0xf13f) 0) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2019d1 : Site 0x2019d1 (Form.legacyStoreImm32 (.rip 0xf139) 0) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2019db : Site 0x2019db (Form.test64 0x4d 0xe4) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2019de : Site 0x2019de (Form.store64 0x4c 5 (.base 5 (.d8 0xd0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2019e2 : Site 0x2019e2 (Form.jcc32 4 0xf8) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2019e8 : Site 0x2019e8 (Form.xor32X 0x45 0xf6) :=
  ⟨Form.xor32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.xor32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2019eb : Site 0x2019eb (Form.nop [] (.sib 0 (some 0) 0 (.d8 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2019f0 : Site 0x2019f0 (Form.lea 0x4b 2 (.sib 12 (some 14) 0 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2019f4 : Site 0x2019f4 (Form.imm32 0xb9 8) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2019f9 : Site 0x2019f9 (Form.move 0x48 0xdf) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2019fc : Site 0x2019fc (Form.lea 0x48 6 (.base 5 (.d8 0xb0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201a00 : Site 0x201a00 (Form.call 0x3f6b) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a05 : Site 0x201a05 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201a08 : Site 0x201a08 (Form.jcc 4 0x16) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a0a : Site 0x201a0a (Form.signed32 0x49 0xc7 0xfffffff2) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201a11 : Site 0x201a11 (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a13 : Site 0x201a13 (Form.jmp32 0x8c) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a20 : Site 0x201a20 (Form.load64 0x48 2 (.base 5 (.d8 0xb0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a24 : Site 0x201a24 (Form.test64 0x48 0xd2) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201a27 : Site 0x201a27 (Form.jcc 4 0x1f) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a29 : Site 0x201a29 (Form.load32X 0x44 5 (.rip 0xf0e4)) :=
  ⟨Form.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a37 : Site 0x201a37 (Form.imm83 .cmp (.rex 0x41) 0xfd 0x1f) :=
  ⟨Form.imm83_ok _ _ _ _ (by decide) (by decide) (by decide), Form.imm83_local _ _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a3b : Site 0x201a3b (Form.jcc 6 0x12) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a3d : Site 0x201a3d (Form.signed32 0x49 0xc7 0xffffffea) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201a44 : Site 0x201a44 (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a46 : Site 0x201a46 (Form.jmp8 0x58) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a48 : Site 0x201a48 (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a4a : Site 0x201a4a (Form.xor32X 0x45 0xff) :=
  ⟨Form.xor32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.xor32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a4d : Site 0x201a4d (Form.jmp8 0x55) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a4f : Site 0x201a4f (Form.load64 0x48 0 (.rip 0xf0c2)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a56 : Site 0x201a56 (Form.lea 0x48 6 (.base 0 (.d32 0x210b20))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201a5d : Site 0x201a5d (Form.imm32 0xb9 0x1000) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a62 : Site 0x201a62 (Form.sub64 0x48 0xc1) :=
  ⟨Form.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.sub64_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a65 : Site 0x201a65 (Form.move 0x48 0xdf) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a68 : Site 0x201a68 (Form.call 0x4343) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a6d : Site 0x201a6d (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201a70 : Site 0x201a70 (Form.jcc 8 0x29) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a72 : Site 0x201a72 (Form.load64 0x48 1 (.rip 0xf09f)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a79 : Site 0x201a79 (Form.move32X 0x44 0xea) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.move32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a7c : Site 0x201a7c (Form.store64 0x48 1 (.abs (some 2) 3 0x211b20)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a84 : Site 0x201a84 (Form.add64 0x48 0xc8) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201a87 : Site 0x201a87 (Form.inc64 0x48 0xc0) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201a8a : Site 0x201a8a (Form.store64 0x48 0 (.rip 0xf087)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a99 : Site 0x201a99 (Form.jmp8 5) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a9b : Site 0x201a9b (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a9d : Site 0x201a9d (Form.move 0x49 0xc7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201aa0 : Site 0x201aa0 (Form.load64 0x4c 5 (.base 5 (.d8 0xd0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201aa4 : Site 0x201aa4 (Form.test8 0xc9) :=
  ⟨Form.test8_ok _ rfl, Form.test8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201aa6 : Site 0x201aa6 (Form.jcc 4 0x18) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201aa8 : Site 0x201aa8 (Form.add8 0x49 0xc6 8) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201aac : Site 0x201aac (Form.cmpImm32 0x49 0xfe 0x100) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201ab3 : Site 0x201ab3 (Form.jcc32 5 0xffffff37) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201ab9 : Site 0x201ab9 (Form.signed32 0x49 0xc7 0xffffffea) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201ac0 : Site 0x201ac0 (Form.test64 0x4d 0xff) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201ac3 : Site 0x201ac3 (Form.jcc 5 9) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201ac5 : Site 0x201ac5 (Form.jmp8 0x21) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201ae0 : Site 0x201ae0 (Form.xor32X 0x45 0xff) :=
  ⟨Form.xor32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.xor32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201ae3 : Site 0x201ae3 (Form.test64 0x4d 0xff) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201ae6 : Site 0x201ae6 (Form.jcc 5 0xe6) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201ae8 : Site 0x201ae8 (Form.test64 0x4d 0xed) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201aeb : Site 0x201aeb (Form.jcc32 4 0xe1) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201af1 : Site 0x201af1 (Form.xor32X 0x45 0xf6) :=
  ⟨Form.xor32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.xor32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201af4 : Site 0x201af4 (Form.lea 0x4c 4 (.base 5 (.d8 0xb0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201af8 : Site 0x201af8 (Form.nop [] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b00 : Site 0x201b00 (Form.lea 0x4b 2 (.sib 14 (some 13) 0 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201b04 : Site 0x201b04 (Form.imm32 0xb9 8) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b09 : Site 0x201b09 (Form.move 0x48 0xdf) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b0c : Site 0x201b0c (Form.move 0x4c 0xe6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b0f : Site 0x201b0f (Form.call 0x3e5c) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b14 : Site 0x201b14 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201b17 : Site 0x201b17 (Form.jcc 4 0x17) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b19 : Site 0x201b19 (Form.signed32 0x49 0xc7 0xfffffff2) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201b20 : Site 0x201b20 (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b22 : Site 0x201b22 (Form.jmp32 0x8d) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b30 : Site 0x201b30 (Form.load64 0x48 2 (.base 5 (.d8 0xb0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b34 : Site 0x201b34 (Form.test64 0x48 0xd2) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201b37 : Site 0x201b37 (Form.jcc 4 0x1f) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b39 : Site 0x201b39 (Form.load32X 0x44 5 (.rip 0xefd4)) :=
  ⟨Form.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b47 : Site 0x201b47 (Form.imm83 .cmp (.rex 0x41) 0xfd 0x1f) :=
  ⟨Form.imm83_ok _ _ _ _ (by decide) (by decide) (by decide), Form.imm83_local _ _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b4b : Site 0x201b4b (Form.jcc 6 0x12) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b4d : Site 0x201b4d (Form.signed32 0x49 0xc7 0xffffffea) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201b54 : Site 0x201b54 (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b56 : Site 0x201b56 (Form.jmp8 0x58) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b58 : Site 0x201b58 (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b5a : Site 0x201b5a (Form.xor32X 0x45 0xff) :=
  ⟨Form.xor32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.xor32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b5d : Site 0x201b5d (Form.jmp8 0x55) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b5f : Site 0x201b5f (Form.load64 0x48 0 (.rip 0xefb2)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b66 : Site 0x201b66 (Form.lea 0x48 6 (.base 0 (.d32 0x210b20))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201b6d : Site 0x201b6d (Form.imm32 0xb9 0x1000) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b72 : Site 0x201b72 (Form.sub64 0x48 0xc1) :=
  ⟨Form.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.sub64_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b75 : Site 0x201b75 (Form.move 0x48 0xdf) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b78 : Site 0x201b78 (Form.call 0x4233) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b7d : Site 0x201b7d (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201b80 : Site 0x201b80 (Form.jcc 8 0x29) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b82 : Site 0x201b82 (Form.load64 0x48 1 (.rip 0xef8f)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b89 : Site 0x201b89 (Form.move32X 0x44 0xea) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.move32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b8c : Site 0x201b8c (Form.store64 0x48 1 (.abs (some 2) 3 0x211b20)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201b94 : Site 0x201b94 (Form.add64 0x48 0xc8) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201b97 : Site 0x201b97 (Form.inc64 0x48 0xc0) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201b9a : Site 0x201b9a (Form.store64 0x48 0 (.rip 0xef77)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201ba9 : Site 0x201ba9 (Form.jmp8 5) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201bab : Site 0x201bab (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201bad : Site 0x201bad (Form.move 0x49 0xc7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201bb0 : Site 0x201bb0 (Form.load64 0x4c 5 (.base 5 (.d8 0xd0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201bb4 : Site 0x201bb4 (Form.test8 0xc9) :=
  ⟨Form.test8_ok _ rfl, Form.test8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201bb6 : Site 0x201bb6 (Form.jcc 4 0x1d) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201bb8 : Site 0x201bb8 (Form.add8 0x49 0xc6 8) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201bbc : Site 0x201bbc (Form.cmpImm32 0x49 0xfe 0x100) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201bc3 : Site 0x201bc3 (Form.jcc32 5 0xffffff37) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201bc9 : Site 0x201bc9 (Form.signed32 0x49 0xc7 0xffffffea) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201bd0 : Site 0x201bd0 (Form.jmp8 3) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201bd2 : Site 0x201bd2 (Form.xor32X 0x45 0xff) :=
  ⟨Form.xor32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.xor32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201bd5 : Site 0x201bd5 (Form.test64 0x4d 0xff) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201bd8 : Site 0x201bd8 (Form.jcc32 5 0xfffffef0) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201bde : Site 0x201bde (Form.legacyStoreImm32 (.base 5 (.d8 0xb0)) 1) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201be5 : Site 0x201be5 (Form.load32 0 (.base 5 (.d8 0xcc))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201be8 : Site 0x201be8 (Form.store32 0 (.base 5 (.d8 0xb4))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201beb : Site 0x201beb (Form.storeImm 0x48 (.base 5 (.d8 0xb8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201bf3 : Site 0x201bf3 (Form.mulImm32 0x48 0xc0 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201bfa : Site 0x201bfa (Form.load64 0x48 0 (.base 0 (.d32 0x222ae8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201c01 : Site 0x201c01 (Form.store64 0x48 0 (.base 5 (.d8 0xc0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201c05 : Site 0x201c05 (Form.lea 0x48 7 (.base 5 (.d8 0xb0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201c09 : Site 0x201c09 (Form.lea 0x48 6 (.base 5 (.d8 0x98))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201c0d : Site 0x201c0d (Form.call 0x42ee) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201c12 : Site 0x201c12 (Form.move 0x49 0xc7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201c15 : Site 0x201c15 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201c18 : Site 0x201c18 (Form.jcc32 5 0xfffffeb0) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201a91 : Site 0x201a91 (FsRecovery.Fork.incMem32 (.rip 0xf079)) :=
  ⟨FsRecovery.Fork.incMem32_ok _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Fork.incMem32_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip201ba1 : Site 0x201ba1 (FsRecovery.Fork.incMem32 (.rip 0xef6d)) :=
  ⟨FsRecovery.Fork.incMem32_ok _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Fork.incMem32_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip201a97 : Site 0x201a97 (PrepCert.Form.immByte 0xb1 1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.immByte_raw 0xb1 1 (by decide) (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip201ba7 : Site 0x201ba7 (PrepCert.Form.immByte 0xb1 1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.immByte_raw 0xb1 1 (by decide) (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.ProcessRun.ExecPre
