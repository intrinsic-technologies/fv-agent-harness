import Kernel.Proofs.DirectBytes

import Kernel.Proofs.UserMapRunMul32
import Kernel.Proofs.PrepMemoryRegs

namespace Kernel.Proofs.Direct.UserAlloc
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip20baef : Site 0x20baef (Form.move 0x4c 0xfe) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20baf2 : Site 0x20baf2 (Form.move32 0xf2) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20baf4 : Site 0x20baf4 (PrepMemory.andImm32 0xe2 0x1fffff) :=
  ⟨PrepMemory.andImm32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bafa : Site 0x20bafa (Form.jcc 5 0x35) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bafc : Site 0x20bafc (Form.imm64 0x48 0xba 0x200000000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bb06 : Site 0x20bb06 (Form.add64 0x48 0xd1) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bb09 : Site 0x20bb09 (Form.cmp64 0x48 0xf1) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bb0c : Site 0x20bb0c (Form.jcc 6 0x23) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bb0e : Site 0x20bb0e (UserMap.sub64 0x48 0xf1) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bb11 : Site 0x20bb11 (Form.cmp64 0x4c 0xf1) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bb14 : Site 0x20bb14 (Form.jcc 2 0x1b) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bb16 : Site 0x20bb16 (Form.move 0x4c 0xf2) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bb19 : Site 0x20bb19 (Form.addImm32 0x48 0xc2 0x1fffff) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bb27 : Site 0x20bb27 (Form.move 0x48 0xdf) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bb2a : Site 0x20bb2a (Form.call 0xffffbf41) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

macro "alloc_unmap_align " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip20baef
   reg_step ip20baf2 with [$args,*]
   reg_step ip20baf4 with [$args,*]
   direct_jcc ip20bafa to 0x20bb31 else 0x20bafc))

macro "alloc_unmap_upper " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip20bafc with [$args,*]
   reg_step ip20bb06 with [$args,*]
   byte_step ip20bb09 with [$args,*]
   direct_jcc ip20bb0c to 0x20bb31 else 0x20bb0e))

macro "alloc_unmap_extent " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip20bb0e with [$args,*]
   byte_step ip20bb11 with [$args,*]
   direct_jcc ip20bb14 to 0x20bb31 else 0x20bb16))

end Kernel.Proofs.Direct.UserAlloc
