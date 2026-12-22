import Kernel.Proofs.DirectExtra

import Kernel.Proofs.UserMapRunMul32
import Kernel.Proofs.BranchJump

namespace Kernel.Proofs.Direct.UserCopy
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip2058ab : Site 0x2058ab (Form.imm32 0xb8 0x20d210) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2058b0 : Site 0x2058b0 (UserMap.sub64 0x48 0xc7) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2058b3 : Site 0x2058b3 (Form.shr64 0x48 0xef 4) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2058b7 : Site 0x2058b7 (UserMap.imul32Imm32 0xff 0xb823ee09) :=
  ⟨UserMap.imul32Imm32_ok _ _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2058bd : Site 0x2058bd (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2058be : Site 0x2058be (Form.jmp32 0x243d) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2059d3 : Site 0x2059d3 (Form.imm32 0xb8 0x20d210) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2059d8 : Site 0x2059d8 (UserMap.sub64 0x48 0xc7) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2059db : Site 0x2059db (Form.shr64 0x48 0xef 4) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2059df : Site 0x2059df (UserMap.imul32Imm32 0xc7 0xb823ee09) :=
  ⟨UserMap.imul32Imm32_ok _ _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2059e5 : Site 0x2059e5 (Form.store32 0 (.base 5 (.d8 0xcc))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2059e8 : Site 0x2059e8 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2059ea : Site 0x2059ea (Form.store64 0x48 0 (.base 5 (.d8 0xd0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2059ee : Site 0x2059ee (Form.jmp8 5) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip205bf6 : Site 0x205bf6 (Form.imm32 0xb8 0x20d210) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205bfb : Site 0x205bfb (UserMap.sub64 0x48 0xc7) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205bfe : Site 0x205bfe (Form.shr64 0x48 0xef 4) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205c02 : Site 0x205c02 (UserMap.imul32Imm32 0xc7 0xb823ee09) :=
  ⟨UserMap.imul32Imm32_ok _ _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205c08 : Site 0x205c08 (Form.store32 0 (.base 5 (.d8 0xcc))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205c0b : Site 0x205c0b (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip205c0d : Site 0x205c0d (Form.store64 0x48 0 (.base 5 (.d8 0xd0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205c11 : Site 0x205c11 (Form.jmp8 0x12) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2059f5 : Site 0x2059f5 (Form.test64 0x48 0xdb) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2059f8 : Site 0x2059f8 (Form.jcc 4 0x65) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205c25 : Site 0x205c25 (Form.test64 0x48 0xdb) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205c28 : Site 0x205c28 (Form.jcc 4 0x65) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2059a3 : Site 0x2059a3 (Form.imm32 0xb8 0x20d210) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2059a8 : Site 0x2059a8 (Form.move 0x48 0xf9) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2059ab : Site 0x2059ab (UserMap.sub64 0x48 0xc1) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2059ae : Site 0x2059ae (Form.shr64 0x48 0xe9 4) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2059b2 : Site 0x2059b2 (UserMap.imul32Imm32 0xc1 0xb823ee09) :=
  ⟨UserMap.imul32Imm32_ok _ _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2059b8 : Site 0x2059b8 (Form.move 0x49 0xfc) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2059bb : Site 0x2059bb (Form.move32 0xc7) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2059bd : Site 0x2059bd (Form.move 0x4c 0xf6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2059c0 : Site 0x2059c0 (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2059c2 : Site 0x2059c2 (Form.call 0x2339) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip205bc3 : Site 0x205bc3 (Form.imm32 0xb8 0x20d210) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205bc8 : Site 0x205bc8 (Form.move 0x48 0xf9) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205bcb : Site 0x205bcb (UserMap.sub64 0x48 0xc1) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205bce : Site 0x205bce (Form.shr64 0x48 0xe9 4) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205bd2 : Site 0x205bd2 (UserMap.imul32Imm32 0xc1 0xb823ee09) :=
  ⟨UserMap.imul32Imm32_ok _ _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205bd8 : Site 0x205bd8 (Form.move 0x49 0xfc) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205bdb : Site 0x205bdb (Form.move32 0xc7) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205bdd : Site 0x205bdd (Form.move 0x4c 0xfe) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205be0 : Site 0x205be0 (Form.imm32 0xb9 1) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205be5 : Site 0x205be5 (Form.call 0x2116) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2059c7 : Site 0x2059c7 (Form.move 0x4c 0xe7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2059ca : Site 0x2059ca (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2059cd : Site 0x2059cd (Form.jcc32 5 0x8c) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205bea : Site 0x205bea (Form.move 0x4c 0xe7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205bed : Site 0x205bed (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205bf0 : Site 0x205bf0 (Form.jcc32 5 0x99) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

macro "access_slot " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2058ab
   reg_step ip2058b0 with [$args,*]
   reg_step ip2058b3 with [$args,*]
   reg_step ip2058b7 with [$args,*]
   direct_step ip2058bd
   · direct_guard [$args,*]
   direct_jump ip2058be to 0x207d00))

macro "copy_from_setup " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2059d3
   reg_step ip2059d8 with [$args,*]
   reg_step ip2059db with [$args,*]
   reg_step ip2059df with [$args,*]
   direct_step ip2059e5
   · direct_guard [$args,*]
   direct_step ip2059e8
   wide_step ip2059ea
   · direct_guard [$args,*]
   direct_jump ip2059ee to 0x2059f5))

macro "copy_to_setup " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip205bf6
   reg_step ip205bfb with [$args,*]
   reg_step ip205bfe with [$args,*]
   reg_step ip205c02 with [$args,*]
   direct_step ip205c08
   · direct_guard [$args,*]
   direct_step ip205c0b
   wide_step ip205c0d
   · direct_guard [$args,*]
   direct_jump ip205c11 to 0x205c25))

macro "copy_from_head " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip2059f5 with [$args,*]
   direct_jcc ip2059f8 to 0x205a5f else 0x2059fa))

macro "copy_to_head " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip205c25 with [$args,*]
   direct_jcc ip205c28 to 0x205c8f else 0x205c2a))

macro "copy_from_check " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2059a3
   direct_step ip2059a8
   reg_step ip2059ab with [$args,*]
   reg_step ip2059ae with [$args,*]
   reg_step ip2059b2 with [$args,*]
   direct_step ip2059b8
   reg_step ip2059bb with [$args,*]
   direct_step ip2059bd
   direct_step ip2059c0
   direct_call ip2059c2 to 0x207d00 return 0x2059c7
   · direct_guard [$args,*]))

macro "copy_to_check " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip205bc3
   direct_step ip205bc8
   reg_step ip205bcb with [$args,*]
   reg_step ip205bce with [$args,*]
   reg_step ip205bd2 with [$args,*]
   direct_step ip205bd8
   reg_step ip205bdb with [$args,*]
   direct_step ip205bdd
   direct_step ip205be0
   direct_call ip205be5 to 0x207d00 return 0x205bea
   · direct_guard [$args,*]))

macro "copy_from_result " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2059c7
   reg_step ip2059ca with [$args,*]
   direct_jcc32 ip2059cd to 0x205a5f else 0x2059d3))

macro "copy_to_result " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip205bea
   reg_step ip205bed with [$args,*]
   direct_jcc32 ip205bf0 to 0x205c8f else 0x205bf6))

end Kernel.Proofs.Direct.UserCopy
