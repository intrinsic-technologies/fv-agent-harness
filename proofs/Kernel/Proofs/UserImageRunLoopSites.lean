import Kernel.Proofs.DirectExtra

namespace Kernel.Proofs.Direct.UserImage
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip20bc60 : Site 0x20bc60 (Form.inc64 0x49 0xc7) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bc63 : Site 0x20bc63 (Form.addImm32 0x48 0xc3 0x1000) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bc6a : Site 0x20bc6a (Form.cmpImm32 0x49 0xff 0x4000) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bc71 : Site 0x20bc71 (Form.jcc 4 0x36) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bc73 : Site 0x20bc73 (Form.storeImm 0x4b (.sib 13 (some 15) 3 (.d8 0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bc7c : Site 0x20bc7c (Form.load64 0x4b 6 (.sib 12 (some 15) 3 .none)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bc84 : Site 0x20bc84 (Form.jcc 4 0xda) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bc86 : Site 0x20bc86 (Form.imm64 0x48 0xb8 0xffffffffff000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bc93 : Site 0x20bc93 (Form.move 0x48 0xdf) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bc96 : Site 0x20bc96 (Form.call 0xffffb2f5) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bc9b : Site 0x20bc9b (Form.move 0x48 0xd8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bc9e : Site 0x20bc9e (Form.orImm8 0x48 0xc8 0x67) :=
  ⟨Form.orImm8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bca2 : Site 0x20bca2 (Form.store64 0x4b 0 (.sib 13 (some 15) 3 (.d8 0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bca7 : Site 0x20bca7 (Form.jmp8 0xb7) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bcf0 : Site 0x20bcf0 (Form.inc64 0x48 0xc3) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bcf3 : Site 0x20bcf3 (Form.addImm32 0x49 0xc5 0x200000) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bcfa : Site 0x20bcfa (Form.cmpImm32 0x48 0xfb 0x4000) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bd01 : Site 0x20bd01 (Form.jcc 4 0x7a) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bd03 : Site 0x20bd03 (Form.storeImm 0x48 (.sib 1 (some 3) 3 .none) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bd0b : Site 0x20bd0b (Form.cmp64 0x4c 0xf3) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bd0e : Site 0x20bd0e (Form.jcc 3 0xe0) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bd10 : Site 0x20bd10 (Form.load64 0x4c 7 (.sib 0 (some 3) 3 .none)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bd18 : Site 0x20bd18 (Form.jcc 4 0xd6) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bd1a : Site 0x20bd1a (Form.imm64 0x48 0xb8 0xffffffffff000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

macro "image_small_tail " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip20bc60 with [$args,*]
   reg_step ip20bc63 with [$args,*]
   reg_step ip20bc6a with [$args,*]
   direct_jcc ip20bc71 to 0x20bca9 else 0x20bc73))

macro "image_small_load " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip20bc73
   · direct_guard [$args,*]
   read_step ip20bc7c with [$args,*]
   · direct_guard [$args,*]))

macro "image_small_test " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_jcc ip20bc84 to 0x20bc60 else 0x20bc86))

macro "image_small_mask " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip20bc86 with [$args,*]))

macro "image_small_call " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip20bc93
   direct_call ip20bc96 to 0x206f90 return 0x20bc9b
   · direct_guard [$args,*]))

macro "image_small_store " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip20bc9b
   reg_step ip20bc9e with [$args,*]
   wide_step ip20bca2
   · direct_guard [$args,*]
   direct_jump ip20bca7 to 0x20bc60))

macro "image_large_tail " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip20bcf0 with [$args,*]
   reg_step ip20bcf3 with [$args,*]
   reg_step ip20bcfa with [$args,*]
   direct_jcc ip20bd01 to 0x20bd7d else 0x20bd03))

macro "image_large_guard " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip20bd03
   · direct_guard [$args,*]
   byte_step ip20bd0b with [$args,*]
   direct_jcc ip20bd0e to 0x20bcf0 else 0x20bd10))

macro "image_large_load " "[" args:term,* "]" : tactic => `(tactic|
  (read_step ip20bd10 with [$args,*]
   · direct_guard [$args,*]))

macro "image_large_test " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_jcc ip20bd18 to 0x20bcf0 else 0x20bd1a))

macro "image_large_mask " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip20bd1a with [$args,*]))

end Kernel.Proofs.Direct.UserImage
