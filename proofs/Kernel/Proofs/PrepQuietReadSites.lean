import Kernel.Proofs.SlotModel
import Kernel.Proofs.UserCopyRunSlotStack

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

theorem saveSites : Direct.UserCopy.SaveSites 0x202520 := by
  constructor <;> decide +kernel

theorem popSites : Direct.UserCopy.PopSites 0x20268a := by
  constructor <;> decide +kernel

theorem ip20252d : Site 0x20252d (Form.push 0x50) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20252e : Site 0x20252e (Form.signed32 0x48 0xc0 0xfffffff7) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202535 : Site 0x202535 (Form.compare8 0x48 0xfe 0x1f) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202539 : Site 0x202539 (Form.jcc 7 0x16) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202551 : Site 0x202551 (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202556 : Site 0x202556 (Form.jcc 5 0x21) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202558 : Site 0x202558 (Form.jmp32 0x129) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20255f : Site 0x20255f (Form.lea 0x48 0 (.sib 6 (some 6) 1 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202563 : Site 0x202563 (Form.lea 0x4c 4 (.abs (some 0) 3 0x211d60)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20256e : Site 0x20256e (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202573 : Site 0x202573 (Form.jcc32 4 0x10d) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202579 : Site 0x202579 (Form.cmpImm32 0x48 0xf9 0x1000) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202580 : Site 0x202580 (Form.imm32 0xbb 0x1000) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202585 : Site 0x202585 (Form.cmov64 0x48 2 0xd9) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20258e : Site 0x20258e (Form.cmp32 0xf8 1) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202591 : Site 0x202591 (Form.jcc32 4 0xdb) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202597 : Site 0x202597 (Form.cmp32 0xf8 2) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20259a : Site 0x20259a (Form.jcc32 4 0xc9) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2025a0 : Site 0x2025a0 (Form.cmp32 0xf8 3) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2025a3 : Site 0x2025a3 (Form.jcc32 5 0xd6) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2025a9 : Site 0x2025a9 (Form.test64 0x48 0xc9) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2025ac : Site 0x2025ac (Form.jcc32 4 0x14e) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2025b7 : Site 0x2025b7 (Form.mulImm32 0x4c 0xe8 0x1018) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2025c5 : Site 0x2025c5 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2025c8 : Site 0x2025c8 (Form.jcc32 4 0x136) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2025ce : Site 0x2025ce (Form.cmp64 0x48 0xd8) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2025d1 : Site 0x2025d1 (Form.cmov64 0x48 2 0xd8) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2025d5 : Site 0x2025d5 (Form.move 0x49 0xff) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2025d8 : Site 0x2025d8 (Form.move 0x49 0xd6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2025db : Site 0x2025db (Form.move 0x48 0xd6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2025de : Site 0x2025de (Form.move 0x48 0xda) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2025e1 : Site 0x2025e1 (Form.imm32 0xb9 1) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2025e6 : Site 0x2025e6 (Form.call 0x32a5) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2025eb : Site 0x2025eb (Form.move 0x48 0xc1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2025ee : Site 0x2025ee (Form.signed32 0x48 0xc0 0xfffffff2) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2025f5 : Site 0x2025f5 (Form.test64 0x48 0xc9) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2025f8 : Site 0x2025f8 (Form.jcc32 5 0x88) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20263e : Site 0x20263e (Form.call 0x354d) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202643 : Site 0x202643 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202646 : Site 0x202646 (Form.signed32 0x48 0xc0 0xfffffff2) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20264d : Site 0x20264d (Form.jcc 5 0x37) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202669 : Site 0x202669 (Form.signed32 0x48 0xc0 0xffffffeb) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202670 : Site 0x202670 (Form.jmp8 0x14) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20267a : Site 0x20267a (Form.cmp32 0xf8 1) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20267d : Site 0x20267d (Form.jcc 5 0x16) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20267f : Site 0x20267f (Form.signed32 0x48 0xc0 0xfffffff7) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202686 : Site 0x202686 (Form.add8 0x48 0xc4 8) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202695 : Site 0x202695 (Form.move 0x49 0xff) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202698 : Site 0x202698 (Form.move 0x49 0xd6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20269b : Site 0x20269b (Form.move 0x48 0xd6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20269e : Site 0x20269e (Form.move 0x48 0xda) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2026a1 : Site 0x2026a1 (Form.imm32 0xb9 1) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2026a6 : Site 0x2026a6 (Form.call 0x31e5) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2026ab : Site 0x2026ab (Form.move 0x48 0xc1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2026ae : Site 0x2026ae (Form.signed32 0x48 0xc0 0xfffffff2) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2026b5 : Site 0x2026b5 (Form.test64 0x48 0xc9) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2026b8 : Site 0x2026b8 (Form.jcc 5 0xcc) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2026bf : Site 0x2026bf (Form.load64 0x49 6 (.sib 12 none 0 (.d8 0x10))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2026c4 : Site 0x2026c4 (Form.imm32 0xba 0x629980) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2026c9 : Site 0x2026c9 (Form.move 0x48 0xd9) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2026cc : Site 0x2026cc (Form.call 0xcaf) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2026d1 : Site 0x2026d1 (Form.move 0x48 0xc3) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2026d4 : Site 0x2026d4 (Form.imm32 0xba 0x629980) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2026d9 : Site 0x2026d9 (Form.move 0x4c 0xff) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2026dc : Site 0x2026dc (Form.move 0x4c 0xf6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2026df : Site 0x2026df (Form.move 0x48 0xc1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2026e2 : Site 0x2026e2 (Form.call 0x34a9) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2026e7 : Site 0x2026e7 (Form.move 0x48 0xc1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2026ea : Site 0x2026ea (Form.signed32 0x48 0xc0 0xfffffff2) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2026f1 : Site 0x2026f1 (Form.test64 0x48 0xc9) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2026f4 : Site 0x2026f4 (Form.jcc 5 0x90) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2026fb : Site 0x2026fb (Form.move 0x48 0xd8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2026fe : Site 0x2026fe (Form.jmp8 0x86) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202700 : Site 0x202700 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202702 : Site 0x202702 (Form.jmp8 0x82) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202704 : Site 0x202704 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202711 : Site 0x202711 (Form.shl64 0x48 0xe0 0x3e) :=
  ⟨Form.shl64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.shl64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202715 : Site 0x202715 (Form.jmp32 0xffffff6c) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.SysRead
