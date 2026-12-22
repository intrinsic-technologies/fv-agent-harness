import Kernel.Proofs.DirectRegs

namespace Kernel.Proofs.Direct.SlotInit
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip2050c0 : Site 0x2050c0 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2050c1 : Site 0x2050c1 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2050c4 : Site 0x2050c4 (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2050c6 : Site 0x2050c6 (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2050c7 : Site 0x2050c7 (Form.move32 0xf8) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2050c9 : Site 0x2050c9 (Form.load64 0x48 3 (.abs (some 0) 3 0x20d120)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2050d1 : Site 0x2050d1 (Form.signed32 0x49 0xc6 0xfffff000) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2050d8 : Site 0x2050d8 (Form.nop [] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2050e0 : Site 0x2050e0 (Form.lea 0x49 7 (.sib 14 (some 3) 0 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2050e4 : Site 0x2050e4 (Form.addImm32 0x48 0xc7 0x1000) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2050eb : Site 0x2050eb (Form.call 0x1e50) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2050f0 : Site 0x2050f0 (Form.addImm32 0x49 0xc6 0x1000) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2050f7 : Site 0x2050f7 (Form.cmpImm32 0x49 0xfe 0x42000) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2050fe : Site 0x2050fe (Form.jcc 2 0xe0) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205100 : Site 0x205100 (Form.move 0x48 0xd8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205103 : Site 0x205103 (Form.shr64 0x48 0xe8 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205107 : Site 0x205107 (Form.imm64 0x48 0xbf 0xffff800000000000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205111 : Site 0x205111 (Form.lea 0x48 2 (.sib 3 (some 7) 0 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205115 : Site 0x205115 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205118 : Site 0x205118 (Form.cmov64 0x48 4 0xd3) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20511c : Site 0x20511c (Form.lea 0x4c 0 (.base 3 (.d32 0x1000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205123 : Site 0x205123 (Form.move 0x4c 0xc0) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205126 : Site 0x205126 (Form.shr64 0x48 0xe8 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20512a : Site 0x20512a (Form.lea 0x48 0 (.sib 3 (some 7) 0 (.d32 0x1000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205132 : Site 0x205132 (Form.cmov64 0x49 4 0xc0) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205136 : Site 0x205136 (Form.lea 0x48 6 (.base 3 (.d32 0x2000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20513d : Site 0x20513d (Form.move 0x48 0xf1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205140 : Site 0x205140 (Form.shr64 0x48 0xe9 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205144 : Site 0x205144 (Form.lea 0x48 1 (.sib 3 (some 7) 0 (.d32 0x2000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20514c : Site 0x20514c (Form.cmov64 0x48 4 0xce) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205150 : Site 0x205150 (Form.load64 0x4c 1 (.rip 0x7eb9)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205157 : Site 0x205157 (Form.move 0x4d 0xca) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20515a : Site 0x20515a (Form.shr64 0x49 0xea 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20515e : Site 0x20515e (Form.lea 0x4d 3 (.sib 9 (some 7) 0 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205162 : Site 0x205162 (Form.test64 0x4d 0xd2) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205165 : Site 0x205165 (Form.cmov64 0x4d 4 0xd9) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205169 : Site 0x205169 (Form.lea 0x4d 2 (.base 9 (.d32 0x1000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205170 : Site 0x205170 (Form.move 0x4d 0xd6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205173 : Site 0x205173 (Form.shr64 0x49 0xee 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205177 : Site 0x205177 (Form.lea 0x49 7 (.sib 9 (some 7) 0 (.d32 0x1000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20517f : Site 0x20517f (Form.cmov64 0x49 4 0xfa) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205183 : Site 0x205183 (Form.orImm8 0x49 0xc8 0x27) :=
  ⟨Form.orImm8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205187 : Site 0x205187 (Form.store64 0x4c 0 (.base 2 .none)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20518a : Site 0x20518a (Form.load64 0x4d 0 (.base 11 (.d32 0x800))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205191 : Site 0x205191 (Form.store64 0x4c 0 (.base 2 (.d32 0x800))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205198 : Site 0x205198 (Form.load64 0x48 2 (.base 7 .none)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20519b : Site 0x20519b (Form.store64 0x48 2 (.base 0 .none)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20519e : Site 0x20519e (Form.load64 0x48 2 (.base 7 (.d8 0x10))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2051a2 : Site 0x2051a2 (Form.store64 0x48 2 (.base 0 (.d8 0x10))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2051a6 : Site 0x2051a6 (Form.load64 0x48 2 (.base 7 (.d8 0x18))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2051aa : Site 0x2051aa (Form.store64 0x48 2 (.base 0 (.d8 0x18))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2051ae : Site 0x2051ae (Form.orImm8 0x48 0xce 0x27) :=
  ⟨Form.orImm8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2051b2 : Site 0x2051b2 (Form.store64 0x48 6 (.base 0 (.d8 0x20))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2051b6 : Site 0x2051b6 (Form.lea 0x48 2 (.base 3 (.d32 0x3000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2051bd : Site 0x2051bd (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2051bf : Site 0x2051bf (Form.nop1) :=
  ⟨Form.nop1_ok, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2051c0 : Site 0x2051c0 (Form.move 0x48 0xd7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2051c3 : Site 0x2051c3 (Form.orImm8 0x48 0xcf 0x27) :=
  ⟨Form.orImm8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2051c7 : Site 0x2051c7 (Form.store64 0x48 7 (.sib 1 (some 6) 3 .none)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2051cb : Site 0x2051cb (Form.inc64 0x48 0xc6) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2051ce : Site 0x2051ce (Form.addImm32 0x48 0xc2 0x1000) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2051d5 : Site 0x2051d5 (Form.compare8 0x48 0xfe 0x20) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2051d9 : Site 0x2051d9 (Form.jcc 5 0xe5) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2051db : Site 0x2051db (Form.addImm32 0x48 0xc3 0x23000) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2051e2 : Site 0x2051e2 (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2051e4 : Site 0x2051e4 (Form.nop [0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2051f0 : Site 0x2051f0 (Form.move 0x48 0xda) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2051f3 : Site 0x2051f3 (Form.orImm8 0x48 0xca 0x27) :=
  ⟨Form.orImm8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2051f7 : Site 0x2051f7 (Form.store64 0x48 2 (.sib 0 (some 1) 3 (.d8 0x40))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2051fc : Site 0x2051fc (Form.inc64 0x48 0xc1) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2051ff : Site 0x2051ff (Form.addImm32 0x48 0xc3 0x1000) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205206 : Site 0x205206 (Form.compare8 0x48 0xf9 0x20) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20520a : Site 0x20520a (Form.jcc 5 0xe4) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20520c : Site 0x20520c (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20520d : Site 0x20520d (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20520f : Site 0x20520f (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip205210 : Site 0x205210 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

macro "slot_entry " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2050c0
   · direct_guard [$args,*]
   direct_step ip2050c1
   reg_step ip2050c4 with [$args,*]
   · direct_guard [$args,*]
   direct_step ip2050c6
   · direct_guard [$args,*]
   reg_step ip2050c7 with [$args,*]
   read_step ip2050c9 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip2050d1 with [$args,*]
   direct_step ip2050d8))

macro "slot_call " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip2050e0 with [$args,*]
   reg_step ip2050e4 with [$args,*]
   direct_call ip2050eb to 0x206f40 return 0x2050f0
   · direct_guard [$args,*]))

macro "slot_cycle " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip2050f0 with [$args,*]
   reg_step ip2050f7 with [$args,*]
   direct_jcc ip2050fe to 0x2050e0 else 0x205100))

macro "slot_root " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip205100
   reg_step ip205103 with [$args,*]
   reg_step ip205107 with [$args,*]
   reg_step ip205111 with [$args,*]
   reg_step ip205115 with [$args,*]
   reg_step ip205118 with [$args,*]
   reg_step ip20511c with [$args,*]
   direct_step ip205123
   reg_step ip205126 with [$args,*]
   reg_step ip20512a with [$args,*]
   reg_step ip205132 with [$args,*]))

macro "slot_dir " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip205136 with [$args,*]
   direct_step ip20513d
   reg_step ip205140 with [$args,*]
   reg_step ip205144 with [$args,*]
   reg_step ip20514c with [$args,*]
   refine Cert.load64Rip ip205150 0x20d010 0x205157 (by decide +kernel) (by decide) rfl ?_ ?_
   all_goals try direct_wide
   · direct_guard [$args,*]))

macro "slot_boot " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip205157
   reg_step ip20515a with [$args,*]
   reg_step ip20515e with [$args,*]
   reg_step ip205162 with [$args,*]
   reg_step ip205165 with [$args,*]
   reg_step ip205169 with [$args,*]
   direct_step ip205170
   reg_step ip205173 with [$args,*]
   reg_step ip205177 with [$args,*]
   reg_step ip20517f with [$args,*]))

macro "slot_copy " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip205183 with [$args,*]
   wide_step ip205187
   · direct_guard [$args,*]
   read_step ip20518a with [$args,*]
   · direct_guard [$args,*]
   wide_step ip205191
   · direct_guard [$args,*]
   read_step ip205198 with [$args,*]
   · direct_guard [$args,*]
   wide_step ip20519b
   · direct_guard [$args,*]
   read_step ip20519e with [$args,*]
   · direct_guard [$args,*]
   wide_step ip2051a2
   · direct_guard [$args,*]
   read_step ip2051a6 with [$args,*]
   · direct_guard [$args,*]
   wide_step ip2051aa
   · direct_guard [$args,*]
   reg_step ip2051ae with [$args,*]
   wide_step ip2051b2
   · direct_guard [$args,*]
   reg_step ip2051b6 with [$args,*]
   direct_step ip2051bd
   reg_step ip2051bf with [$args,*]))

macro "slot_leaf " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2051c0
   reg_step ip2051c3 with [$args,*]
   wide_step ip2051c7
   · direct_guard [$args,*]
   reg_step ip2051cb with [$args,*]
   reg_step ip2051ce with [$args,*]
   direct_step ip2051d5
   direct_jcc ip2051d9 to 0x2051c0 else 0x2051db))

macro "slot_large " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip2051db with [$args,*]
   direct_step ip2051e2
   direct_step ip2051e4))

macro "slot_huge " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2051f0
   reg_step ip2051f3 with [$args,*]
   wide_step ip2051f7
   · direct_guard [$args,*]
   reg_step ip2051fc with [$args,*]
   reg_step ip2051ff with [$args,*]
   direct_step ip205206
   direct_jcc ip20520a to 0x2051f0 else 0x20520c))

macro "slot_exit " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip20520c
   · direct_guard [$args,*]
   reg_step ip20520d with [$args,*]
   · direct_guard [$args,*]
   direct_step ip20520f
   · direct_guard [$args,*]
   direct_return ip205210 to 0x2089c7 with [$args,*]))

end Kernel.Proofs.Direct.SlotInit
