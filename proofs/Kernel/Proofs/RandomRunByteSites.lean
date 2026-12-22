import Kernel.Proofs.DirectExtra

namespace Kernel.Proofs.Direct.RandomRun
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip206c4a : Site 0x206c4a (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206c4c : Site 0x206c4c (Form.xor32 0xd2) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206c4e : Site 0x206c4e (Form.nop2) :=
  ⟨Form.nop2_ok, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206c50 : Site 0x206c50 (Form.move32 0xd1) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206c55 : Site 0x206c55 (Form.load32 6 (.sib 5 (some 1) 0 (.d8 0x90))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206c59 : Site 0x206c59 (Form.move32 0xc1) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206c60 : Site 0x206c60 (Form.store8X 0x41 6 (.base 13 (.d32 0x629980))) :=
  ⟨Form.store8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206c67 : Site 0x206c67 (Form.inc64 0x49 0xc5) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206c6a : Site 0x206c6a (Form.cmp32 0xfa 0x3e) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206c6d : Site 0x206c6d (Form.jcc 7 0xc1) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206c6f : Site 0x206c6f (Form.inc32 0xc2) :=
  ⟨Form.inc32_ok _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206c74 : Site 0x206c74 (Form.cmp64 0x49 0xdd) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206c77 : Site 0x206c77 (Form.jcc 2 0xd7) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206c79 : Site 0x206c79 (Form.jmp8 0xb5) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206c30 : Site 0x206c30 (Form.cmp64 0x49 0xdd) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206c33 : Site 0x206c33 (Form.jcc 3 0x46) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206c13 : Site 0x206c13 (Form.load64 0x4c 6 (.rip 0x422d46)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206c1d : Site 0x206c1d (Form.lea 0x4c 4 (.base 5 (.d8 0x90))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206c21 : Site 0x206c21 (Form.jmp8 0x12) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

macro "random_extract_init " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip206c4a
   direct_step ip206c4c
   byte_step ip206c4e with [$args,*]))

macro "random_extract_move " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip206c50 with [$args,*]))

macro "random_extract_inc " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip206c6f with [$args,*]))

macro "random_extract_test " "[" args:term,* "]" : tactic => `(tactic|
  (byte_step ip206c74 with [$args,*]
   direct_jcc ip206c77 to 0x206c50 else 0x206c79))

macro "random_extract_stop " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_jump ip206c79 to 0x206c30))

macro "random_block_test " "[" args:term,* "]" : tactic => `(tactic|
  (byte_step ip206c30 with [$args,*]
   direct_jcc ip206c33 to 0x206c7b else 0x206c35))

macro "random_block_ctr " "[" args:term,* "]" : tactic => `(tactic|
  (refine Cert.load64Rip ip206c13 0x629960 0x206c1a (by decide +kernel) (by decide) rfl ?_ ?_
   all_goals try direct_wide
   · direct_guard [$args,*]))

macro "random_block_ptr " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip206c1d with [$args,*]
   direct_jump ip206c21 to 0x206c35))

end Kernel.Proofs.Direct.RandomRun
