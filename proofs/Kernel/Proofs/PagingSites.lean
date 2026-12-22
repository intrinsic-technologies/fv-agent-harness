import Kernel.Proofs.DirectRegs

namespace Kernel.Proofs.Direct.Paging
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip208020 : Site 0x208020 (Form.call 0x8ab) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2088d0 : Site 0x2088d0 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2088d1 : Site 0x2088d1 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2088d4 : Site 0x2088d4 (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2088d5 : Site 0x2088d5 (Form.push 0x50) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2088d6 : Site 0x2088d6 (Form.load64 0x48 1 (.rip 0x4733)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2088dd : Site 0x2088dd (Form.lea 0x48 2 (.base 1 (.d32 0x1000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2088e4 : Site 0x2088e4 (Form.move 0x48 0xd6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2088e7 : Site 0x2088e7 (Form.shr64 0x48 0xee 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2088eb : Site 0x2088eb (Form.imm64 0x48 0xbf 0xffff800000001000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2088f5 : Site 0x2088f5 (Form.lea 0x48 0 (.sib 1 (some 7) 0 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2088f9 : Site 0x2088f9 (Form.test64 0x48 0xf6) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2088fc : Site 0x2088fc (Form.cmov64 0x48 4 0xc2) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208900 : Site 0x208900 (Form.lea 0x48 6 (.base 1 (.d32 0x6000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208907 : Site 0x208907 (Form.lea 0x48 2 (.base 1 (.d32 0x7000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20890e : Site 0x20890e (Form.lea 0x4c 1 (.base 1 (.d32 0x3000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208915 : Site 0x208915 (Form.lea 0x4c 0 (.base 1 (.d32 0x8000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20891c : Site 0x20891c (Form.move 0x4d 0xca) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20891f : Site 0x20891f (Form.shr64 0x49 0xea 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208923 : Site 0x208923 (Form.lea 0x4c 2 (.sib 1 (some 7) 0 (.d32 0x2000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20892b : Site 0x20892b (Form.cmov64 0x4d 4 0xd1) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20892f : Site 0x20892f (Form.imm64 0x49 0xbb 0x80000000a800007b) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208939 : Site 0x208939 (Form.store64 0x4d 3 (.base 10 .none)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20893c : Site 0x20893c (Form.lea 0x49 3 (.base 11 (.d32 0x1000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208943 : Site 0x208943 (Form.store64 0x49 3 (.base 10 (.d8 8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208947 : Site 0x208947 (Form.move 0x4d 0xc2) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20894a : Site 0x20894a (Form.shr64 0x49 0xea 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20894e : Site 0x20894e (Form.lea 0x4c 2 (.sib 1 (some 7) 0 (.d32 0x7000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208956 : Site 0x208956 (Form.cmov64 0x4d 4 0xd0) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20895a : Site 0x20895a (Form.orImm32 0x49 0xcb 0x42600000) :=
  ⟨Form.orImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208961 : Site 0x208961 (Form.store64 0x4d 3 (.base 10 .none)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208964 : Site 0x208964 (Form.orImm8 0x49 0xc9 0x23) :=
  ⟨Form.orImm8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208968 : Site 0x208968 (Form.move 0x49 0xf2) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20896b : Site 0x20896b (Form.shr64 0x49 0xea 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20896f : Site 0x20896f (Form.lea 0x4c 2 (.sib 1 (some 7) 0 (.d32 0x5000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208977 : Site 0x208977 (Form.cmov64 0x4c 4 0xd6) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20897b : Site 0x20897b (Form.store64 0x4d 1 (.base 10 (.d32 0xa00))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208982 : Site 0x208982 (Form.orImm8 0x49 0xc8 0x23) :=
  ⟨Form.orImm8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208986 : Site 0x208986 (Form.move 0x49 0xd1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208989 : Site 0x208989 (Form.shr64 0x49 0xe9 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20898d : Site 0x20898d (Form.lea 0x48 1 (.sib 1 (some 7) 0 (.d32 0x6000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208995 : Site 0x208995 (Form.cmov64 0x48 4 0xca) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208999 : Site 0x208999 (Form.store64 0x4c 0 (.base 1 (.d32 0xa98))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2089a0 : Site 0x2089a0 (Form.orImm8 0x48 0xce 0x23) :=
  ⟨Form.orImm8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2089a4 : Site 0x2089a4 (Form.store64 0x48 6 (.base 0 (.d8 0x10))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2089a8 : Site 0x2089a8 (Form.orImm8 0x48 0xca 0x23) :=
  ⟨Form.orImm8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2089ac : Site 0x2089ac (Form.store64 0x48 2 (.base 0 (.d8 0x18))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2089b0 : Site 0x2089b0 (Form.xor32 0xdb) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2089b2 : Site 0x2089b2 (Form.nop [0x66,0x66,0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2089c0 : Site 0x2089c0 (Form.move32 0xdf) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2089c2 : Site 0x2089c2 (Form.call 0xffffc6f9) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2089c7 : Site 0x2089c7 (Form.inc32 0xc3) :=
  ⟨Form.inc32_ok _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2089c9 : Site 0x2089c9 (Form.cmp32 0xfb 0x10) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2089cc : Site 0x2089cc (Form.jcc 5 0xf2) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2089ce : Site 0x2089ce (Form.add8 0x48 0xc4 8) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2089d2 : Site 0x2089d2 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2089d3 : Site 0x2089d3 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2089d4 : Site 0x2089d4 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

macro "paging_entry " "[" args:term,* "]" : tactic => `(tactic|
  (direct_call ip208020 to 0x2088d0 return 0x208025
   · direct_guard [$args,*]
   direct_step ip2088d0
   · direct_guard [$args,*]
   direct_step ip2088d1
   direct_step ip2088d4
   · direct_guard [$args,*]
   direct_step ip2088d5
   · direct_guard [$args,*]
   refine Cert.load64Rip ip2088d6 0x20d010 0x2088dd (by decide +kernel) (by decide) rfl ?_ ?_
   all_goals try direct_wide
   · direct_guard [$args,*]))

macro "paging_root " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip2088dd with [$args,*]
   direct_step ip2088e4
   reg_step ip2088e7 with [$args,*]
   reg_step ip2088eb with [$args,*]
   reg_step ip2088f5 with [$args,*]
   reg_step ip2088f9 with [$args,*]
   reg_step ip2088fc with [$args,*]
   reg_step ip208900 with [$args,*]
   reg_step ip208907 with [$args,*]
   reg_step ip20890e with [$args,*]))

macro "paging_nic " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip208915 with [$args,*]
   direct_step ip20891c
   reg_step ip20891f with [$args,*]
   reg_step ip208923 with [$args,*]
   reg_step ip20892b with [$args,*]
   reg_step ip20892f with [$args,*]
   wide_step ip208939
   · direct_guard [$args,*]
   reg_step ip20893c with [$args,*]
   wide_step ip208943
   · direct_guard [$args,*]))

macro "paging_uart " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip208947
   reg_step ip20894a with [$args,*]
   reg_step ip20894e with [$args,*]
   reg_step ip208956 with [$args,*]
   reg_step ip20895a with [$args,*]
   wide_step ip208961
   · direct_guard [$args,*]))

macro "paging_dir " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip208964 with [$args,*]
   direct_step ip208968
   reg_step ip20896b with [$args,*]
   reg_step ip20896f with [$args,*]
   reg_step ip208977 with [$args,*]
   wide_step ip20897b
   · direct_guard [$args,*]))

macro "paging_ptr " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip208982 with [$args,*]
   direct_step ip208986
   reg_step ip208989 with [$args,*]
   reg_step ip20898d with [$args,*]
   reg_step ip208995 with [$args,*]
   wide_step ip208999
   · direct_guard [$args,*]
   reg_step ip2089a0 with [$args,*]
   wide_step ip2089a4
   · direct_guard [$args,*]
   reg_step ip2089a8 with [$args,*]
   wide_step ip2089ac
   · direct_guard [$args,*]
   direct_step ip2089b0
   direct_step ip2089b2))

macro "paging_call " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip2089c0 with [$args,*]
   direct_call ip2089c2 to 0x2050c0 return 0x2089c7
   · direct_guard [$args,*]))

macro "paging_cycle " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip2089c7 with [$args,*]
   reg_step ip2089c9 with [$args,*]
   direct_jcc ip2089cc to 0x2089c0 else 0x2089ce))

macro "paging_exit " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2089ce
   direct_step ip2089d2
   · direct_guard [$args,*]
   direct_step ip2089d3
   · direct_guard [$args,*]
   direct_return ip2089d4 to 0x208025 with [$args,*]))

end Kernel.Proofs.Direct.Paging
