import Kernel.Proofs.UserMapRunRegs

namespace Kernel.Proofs.Direct.UserMap
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip205620 : Site 0x205620 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip205621 : Site 0x205621 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205624 : Site 0x205624 (Form.imm32 0xb8 0x20d210) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205629 : Site 0x205629 (Form.move 0x48 0xf9) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20562c : Site 0x20562c (sub64 0x48 0xc1) :=
  ⟨sub64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20562f : Site 0x20562f (sar64 0x48 0xf9 0x4) :=
  ⟨sar64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205633 : Site 0x205633 (Form.imm64 0x48 0xb8 0x823ee08fb823ee09) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20563d : Site 0x20563d (imul64 0x48 0xc1) :=
  ⟨imul64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205641 : Site 0x205641 (Form.move32 0xc1) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205643 : Site 0x205643 (Form.load64 0x48 2 (.abs (some 1) 3 0x20d120)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20564b : Site 0x20564b (Form.lea 0x48 6 (.base 2 (.d32 0x3000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205652 : Site 0x205652 (Form.move 0x49 0xf0) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205655 : Site 0x205655 (Form.shr64 0x49 0xe8 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205659 : Site 0x205659 (Form.imm64 0x48 0xb9 0xffff800000003000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205663 : Site 0x205663 (Form.add64 0x48 0xd1) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205666 : Site 0x205666 (Form.test64 0x4d 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205669 : Site 0x205669 (Form.cmov64 0x48 4 0xce) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20566d : Site 0x20566d (Form.xor32 0xd2) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20566f : Site 0x20566f (Form.nop1) :=
  ⟨Form.nop1_ok, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

macro "unmap_enter " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip205620
   · direct_guard [$args,*]
   direct_step ip205621
   direct_step ip205624
   direct_step ip205629
   reg_step ip20562c with [$args,*]
   reg_step ip20562f with [$args,*]
   reg_step ip205633 with [$args,*]
   reg_step ip20563d with [$args,*]
   reg_step ip205641 with [$args,*]
   read_step ip205643 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip20564b with [$args,*]
   direct_step ip205652
   reg_step ip205655 with [$args,*]
   reg_step ip205659 with [$args,*]
   reg_step ip205663 with [$args,*]
   reg_step ip205666 with [$args,*]
   reg_step ip205669 with [$args,*]
   direct_step ip20566d
   reg_step ip20566f with [$args,*]))

end Kernel.Proofs.Direct.UserMap
