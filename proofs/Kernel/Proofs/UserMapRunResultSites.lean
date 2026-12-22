import Kernel.Proofs.DirectBytes
import Kernel.Proofs.PrepMemoryRegs

namespace Kernel.Proofs.Direct.UserMap
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip207c00 : Site 0x207c00 (Form.imm64 0x48 0xbf 0xffffffffff000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207c0d : Site 0x207c0d (Form.add64 0x48 0xca) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207c10 : Site 0x207c10 (PrepMemory.andImm32 0xe6 0xfff) :=
  ⟨PrepMemory.andImm32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207c16 : Site 0x207c16 (Form.or64 0x48 0xc6) :=
  ⟨Form.or64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.or64_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207c19 : Site 0x207c19 (Form.xor32 0xff) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207c1b : Site 0x207c1b (Form.cmp64 0x48 0xd0) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207c1e : Site 0x207c1e (Form.cmov64 0x48 3 0xf7) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207c22 : Site 0x207c22 (Form.cmp64 0x48 0xc8) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207c25 : Site 0x207c25 (Form.cmov64 0x48 2 0xf7) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207c29 : Site 0x207c29 (Form.move 0x48 0xf0) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207cf1 : Site 0x207cf1 (PrepMemory.andImm32 0xe6 0x1fffff) :=
  ⟨PrepMemory.andImm32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207cf7 : Site 0x207cf7 (Form.or64 0x48 0xf7) :=
  ⟨Form.or64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.or64_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207cfa : Site 0x207cfa (Form.move 0x48 0xf8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

macro "pte_mask " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip207c00 with [$args,*]))

macro "pte_result " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip207c0d with [$args,*]
   reg_step ip207c10 with [$args,*]
   wide_step ip207c16
   direct_step ip207c19
   byte_step ip207c1b with [$args,*]
   reg_step ip207c1e with [$args,*]
   byte_step ip207c22 with [$args,*]
   reg_step ip207c25 with [$args,*]
   direct_step ip207c29))

macro "pde_result " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip207cf1 with [$args,*]
   wide_step ip207cf7
   direct_step ip207cfa))

end Kernel.Proofs.Direct.UserMap
