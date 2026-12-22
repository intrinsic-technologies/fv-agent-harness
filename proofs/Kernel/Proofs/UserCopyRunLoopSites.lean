import Kernel.Proofs.DirectExtra

import Kernel.Proofs.PrepCertExtra
import Kernel.Proofs.PrepPciRegs
import Kernel.Proofs.UserMapRunMul32

namespace Kernel.Proofs.Direct.UserCopy.Bulk
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip2059fa : Site 0x2059fa (Form.load32 7 (.base 5 (.d8 0xcc))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2059fd : Site 0x2059fd (Form.move 0x4c 0xf6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205a00 : Site 0x205a00 (Form.call 0x218b) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip205a05 : Site 0x205a05 (Form.move 0x49 0xc4) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205a08 : Site 0x205a08 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205a0b : Site 0x205a0b (Form.jcc 4 0xe3) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205a0d : Site 0x205a0d (PrepCert.Form.move32X 0x44 0xf0) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205a10 : Site 0x205a10 (PrepPci.andEax 0xfff) :=
  ⟨PrepPci.andEax_ok _, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205a15 : Site 0x205a15 (Form.imm32X 0x41 0xbd 0x1000) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205a1b : Site 0x205a1b (UserMap.sub64 0x49 0xc5) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205a1e : Site 0x205a1e (Form.cmp64 0x49 0xdd) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205a21 : Site 0x205a21 (Form.cmov64 0x4c 3 0xeb) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205a25 : Site 0x205a25 (Form.move 0x4c 0xe0) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205a28 : Site 0x205a28 (Form.shr64 0x48 0xe8 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205a2c : Site 0x205a2c (Form.imm64 0x48 0xb9 0xffff800000000000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205a36 : Site 0x205a36 (Form.lea 0x49 6 (.sib 12 (some 1) 0 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205a3a : Site 0x205a3a (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205a3d : Site 0x205a3d (Form.cmov64 0x49 4 0xf4) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205a41 : Site 0x205a41 (Form.move 0x4c 0xff) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205a44 : Site 0x205a44 (Form.move 0x4c 0xea) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205a47 : Site 0x205a47 (Form.call 0x1414) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip205a4c : Site 0x205a4c (Form.add64 0x4d 0xef) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205a4f : Site 0x205a4f (Form.add64 0x4d 0xee) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205a52 : Site 0x205a52 (UserMap.sub64 0x4c 0xeb) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205a55 : Site 0x205a55 (Form.jmp8 0x99) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2059f0 : Site 0x2059f0 (Form.test64 0x4d 0xe4) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2059f3 : Site 0x2059f3 (Form.jcc 4 0x62) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205c2a : Site 0x205c2a (Form.load32 7 (.base 5 (.d8 0xcc))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205c2d : Site 0x205c2d (Form.move 0x4c 0xfe) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205c30 : Site 0x205c30 (Form.call 0x1f5b) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip205c35 : Site 0x205c35 (Form.move 0x49 0xc4) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205c38 : Site 0x205c38 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205c3b : Site 0x205c3b (Form.jcc 4 0xe3) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205c3d : Site 0x205c3d (PrepCert.Form.move32X 0x44 0xf8) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205c40 : Site 0x205c40 (PrepPci.andEax 0xfff) :=
  ⟨PrepPci.andEax_ok _, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205c45 : Site 0x205c45 (Form.imm32X 0x41 0xbd 0x1000) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205c4b : Site 0x205c4b (UserMap.sub64 0x49 0xc5) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205c4e : Site 0x205c4e (Form.cmp64 0x49 0xdd) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205c51 : Site 0x205c51 (Form.cmov64 0x4c 3 0xeb) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205c55 : Site 0x205c55 (Form.move 0x4c 0xe0) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205c58 : Site 0x205c58 (Form.shr64 0x48 0xe8 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205c5c : Site 0x205c5c (Form.imm64 0x48 0xb9 0xffff800000000000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205c66 : Site 0x205c66 (Form.lea 0x49 7 (.sib 12 (some 1) 0 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205c6a : Site 0x205c6a (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205c6d : Site 0x205c6d (Form.cmov64 0x49 4 0xfc) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205c71 : Site 0x205c71 (Form.move 0x4c 0xf6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205c74 : Site 0x205c74 (Form.move 0x4c 0xea) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205c77 : Site 0x205c77 (Form.call 0x11e4) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip205c7c : Site 0x205c7c (Form.add64 0x4d 0xee) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205c7f : Site 0x205c7f (Form.add64 0x4d 0xef) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205c82 : Site 0x205c82 (UserMap.sub64 0x4c 0xeb) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205c85 : Site 0x205c85 (Form.jmp8 0x99) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip205c20 : Site 0x205c20 (Form.test64 0x4d 0xe4) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205c23 : Site 0x205c23 (Form.jcc 4 0x62) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

macro "bulk_from_lookup " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2059fa
   · direct_guard [$args,*]
   direct_step ip2059fd
   direct_call ip205a00 to 0x207b90 return 0x205a05
   · direct_guard [$args,*]))

macro "bulk_from_physical " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip205a05
   reg_step ip205a08 with [$args,*]
   direct_jcc ip205a0b to 0x2059f0 else 0x205a0d))

macro "bulk_from_count " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip205a0d with [$args,*]
   reg_step ip205a10 with [$args,*]
   extra_step ip205a15 with [$args,*]
   reg_step ip205a1b with [$args,*]
   byte_step ip205a1e with [$args,*]
   reg_step ip205a21 with [$args,*]))

macro "bulk_from_memcpy " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip205a25
   reg_step ip205a28 with [$args,*]
   reg_step ip205a2c with [$args,*]
   reg_step ip205a36 with [$args,*]
   reg_step ip205a3a with [$args,*]
   reg_step ip205a3d with [$args,*]
   direct_step ip205a41
   direct_step ip205a44
   direct_call ip205a47 to 0x206e60 return 0x205a4c
   · direct_guard [$args,*]))

macro "bulk_from_back " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip205a4c with [$args,*]
   reg_step ip205a4f with [$args,*]
   reg_step ip205a52 with [$args,*]
   direct_jump ip205a55 to 0x2059f0))

macro "bulk_from_more " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip2059f0 with [$args,*]
   direct_jcc ip2059f3 to 0x205a57 else 0x2059f5))

macro "bulk_to_lookup " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip205c2a
   · direct_guard [$args,*]
   direct_step ip205c2d
   direct_call ip205c30 to 0x207b90 return 0x205c35
   · direct_guard [$args,*]))

macro "bulk_to_physical " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip205c35
   reg_step ip205c38 with [$args,*]
   direct_jcc ip205c3b to 0x205c20 else 0x205c3d))

macro "bulk_to_count " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip205c3d with [$args,*]
   reg_step ip205c40 with [$args,*]
   extra_step ip205c45 with [$args,*]
   reg_step ip205c4b with [$args,*]
   byte_step ip205c4e with [$args,*]
   reg_step ip205c51 with [$args,*]))

macro "bulk_to_memcpy " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip205c55
   reg_step ip205c58 with [$args,*]
   reg_step ip205c5c with [$args,*]
   reg_step ip205c66 with [$args,*]
   reg_step ip205c6a with [$args,*]
   reg_step ip205c6d with [$args,*]
   direct_step ip205c71
   direct_step ip205c74
   direct_call ip205c77 to 0x206e60 return 0x205c7c
   · direct_guard [$args,*]))

macro "bulk_to_back " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip205c7c with [$args,*]
   reg_step ip205c7f with [$args,*]
   reg_step ip205c82 with [$args,*]
   direct_jump ip205c85 to 0x205c20))

macro "bulk_to_more " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip205c20 with [$args,*]
   direct_jcc ip205c23 to 0x205c87 else 0x205c25))

end Kernel.Proofs.Direct.UserCopy.Bulk
