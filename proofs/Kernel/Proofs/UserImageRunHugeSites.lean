import Kernel.Proofs.DirectExtra

namespace Kernel.Proofs.Direct.UserImage
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip20bca9 : Site 0x20bca9 (Form.load64 0x48 2 (.base 5 (.d8 0xd0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bcad : Site 0x20bcad (Form.lea 0x48 0 (.base 2 (.d32 0x23000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bcb4 : Site 0x20bcb4 (Form.move 0x48 0xc1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bcb7 : Site 0x20bcb7 (Form.shr64 0x48 0xe9 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bcbb : Site 0x20bcbb (Form.imm64 0x48 0xb9 0xffff800000003000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bcc5 : Site 0x20bcc5 (Form.lea 0x48 1 (.sib 1 (some 2) 0 (.d32 0x20000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bccd : Site 0x20bccd (Form.cmov64 0x48 4 0xc8) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bcd1 : Site 0x20bcd1 (Form.load64 0x4c 5 (.base 5 (.d8 0xc8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bcd5 : Site 0x20bcd5 (Form.addImm32 0x49 0xc5 0x4000000) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bcdc : Site 0x20bcdc (Form.store64 0x4c 5 (.base 5 (.d8 0xc8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bce0 : Site 0x20bce0 (Form.xor32 0xdb) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bce2 : Site 0x20bce2 (Form.load64 0x48 0 (.base 5 (.d8 0xc0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bce6 : Site 0x20bce6 (Form.store64 0x4c 6 (.base 5 (.d8 0xb8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bcea : Site 0x20bcea (Form.store64 0x48 1 (.base 5 (.d8 0xd0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bcee : Site 0x20bcee (Form.jmp8 0x13) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bd27 : Site 0x20bd27 (Form.move 0x49 0xde) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bd2a : Site 0x20bd2a (Form.shl64 0x49 0xe6 0x15) :=
  ⟨Form.shl64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.shl64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bd35 : Site 0x20bd35 (Form.nop [0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bd40 : Site 0x20bd40 (Form.lea 0x4b 7 (.sib 12 (some 13) 0 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bd44 : Site 0x20bd44 (Form.lea 0x4b 6 (.sib 15 (some 12) 0 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bd48 : Site 0x20bd48 (Form.call 0xffffb243) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bd4d : Site 0x20bd4d (Form.lea 0x49 0 (.sib 12 none 0 (.d32 0x1000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bd55 : Site 0x20bd55 (Form.cmpImm32 0x49 0xfc 0x1ff000) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bd5c : Site 0x20bd5c (Form.move 0x49 0xc4) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bd5f : Site 0x20bd5f (Form.jcc 2 0xdf) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bd61 : Site 0x20bd61 (Form.orImm32 0x49 0xce 0xe7) :=
  ⟨Form.orImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bd68 : Site 0x20bd68 (Form.load64 0x48 1 (.base 5 (.d8 0xd0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bd6c : Site 0x20bd6c (Form.store64 0x4c 6 (.sib 1 (some 3) 3 .none)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bd70 : Site 0x20bd70 (Form.load64 0x4c 6 (.base 5 (.d8 0xb8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bd74 : Site 0x20bd74 (Form.load64 0x48 0 (.base 5 (.d8 0xc0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bd78 : Site 0x20bd78 (Form.jmp32 0xffffff73) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

macro "image_large_dest " "[" args:term,* "]" : tactic => `(tactic|
  (read_step ip20bca9 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip20bcad with [$args,*]
   direct_step ip20bcb4
   reg_step ip20bcb7 with [$args,*]
   reg_step ip20bcbb with [$args,*]
   reg_step ip20bcc5 with [$args,*]
   reg_step ip20bccd with [$args,*]))

macro "image_large_base " "[" args:term,* "]" : tactic => `(tactic|
  (read_step ip20bcd1 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip20bcd5 with [$args,*]
   wide_step ip20bcdc
   · direct_guard [$args,*]
   direct_step ip20bce0))

macro "image_large_init " "[" args:term,* "]" : tactic => `(tactic|
  (read_step ip20bce2 with [$args,*]
   · direct_guard [$args,*]
   wide_step ip20bce6
   · direct_guard [$args,*]
   wide_step ip20bcea
   · direct_guard [$args,*]
   direct_jump ip20bcee to 0x20bd03))

macro "image_large_shift " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_step ip20bd27
   wide_step ip20bd2a))

macro "image_large_pad " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_step ip20bd35))

macro "image_large_call " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip20bd40 with [$args,*]
   reg_step ip20bd44 with [$args,*]
   direct_call ip20bd48 to 0x206f90 return 0x20bd4d
   · direct_guard [$args,*]))

macro "image_large_cycle " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip20bd4d with [$args,*]
   reg_step ip20bd55 with [$args,*]
   direct_step ip20bd5c
   direct_jcc ip20bd5f to 0x20bd40 else 0x20bd61))

macro "image_large_store " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip20bd61 with [$args,*]
   read_step ip20bd68 with [$args,*]
   · direct_guard [$args,*]
   wide_step ip20bd6c
   · direct_guard [$args,*]))

macro "image_large_restore " "[" args:term,* "]" : tactic => `(tactic|
  (read_step ip20bd70 with [$args,*]
   · direct_guard [$args,*]
   read_step ip20bd74 with [$args,*]
   · direct_guard [$args,*]
   direct_jump ip20bd78 to 0x20bcf0))

end Kernel.Proofs.Direct.UserImage
