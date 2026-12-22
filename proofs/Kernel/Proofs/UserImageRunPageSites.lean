import Kernel.Proofs.DirectRegs

namespace Kernel.Proofs.Direct.UserImage.Page
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip206f90 : Site 0x206f90 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206f91 : Site 0x206f91 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206f94 : Site 0x206f94 (Form.move 0x48 0xfa) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206f97 : Site 0x206f97 (Form.shr64 0x48 0xea 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206f9b : Site 0x206f9b (Form.imm64 0x48 0xb8 0xffff800000000000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206fa5 : Site 0x206fa5 (Form.lea 0x48 1 (.sib 7 (some 0) 0 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206fa9 : Site 0x206fa9 (Form.test64 0x48 0xd2) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206fac : Site 0x206fac (Form.cmov64 0x48 4 0xcf) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206fb0 : Site 0x206fb0 (Form.move 0x48 0xf2) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206fb3 : Site 0x206fb3 (Form.shr64 0x48 0xea 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206fb7 : Site 0x206fb7 (Form.add64 0x48 0xf0) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206fba : Site 0x206fba (Form.test64 0x48 0xd2) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206fbd : Site 0x206fbd (Form.cmov64 0x48 4 0xc6) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206fc1 : Site 0x206fc1 (Form.xor32 0xd2) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206fc3 : Site 0x206fc3 (Form.nop [0x66,0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206fd8 : Site 0x206fd8 (Form.inc64 0x48 0xc2) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206fdb : Site 0x206fdb (Form.cmpImm32 0x48 0xfa 0x200) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206fe2 : Site 0x206fe2 (Form.jcc 5 0xec) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206fe4 : Site 0x206fe4 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206fe5 : Site 0x206fe5 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

macro "image_page_enter " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip206f90
   · direct_guard [$args,*]
   direct_step ip206f91
   direct_step ip206f94
   reg_step ip206f97 with [$args,*]
   reg_step ip206f9b with [$args,*]
   reg_step ip206fa5 with [$args,*]
   reg_step ip206fa9 with [$args,*]
   reg_step ip206fac with [$args,*]
   direct_step ip206fb0
   reg_step ip206fb3 with [$args,*]
   reg_step ip206fb7 with [$args,*]
   reg_step ip206fba with [$args,*]
   reg_step ip206fbd with [$args,*]
   direct_step ip206fc1
   direct_step ip206fc3))

macro "image_page_next " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip206fd8 with [$args,*]
   reg_step ip206fdb with [$args,*]
   direct_jcc ip206fe2 to 0x206fd0 else 0x206fe4))

end Kernel.Proofs.Direct.UserImage.Page
