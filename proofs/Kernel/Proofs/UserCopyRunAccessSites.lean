import Kernel.Proofs.DirectRegs

namespace Kernel.Proofs.Direct.UserCopy.Access
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip205890 : Site 0x205890 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip205891 : Site 0x205891 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205894 : Site 0x205894 (Form.test64 0x48 0xd2) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205897 : Site 0x205897 (Form.jcc 4 0xe) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205899 : Site 0x205899 (Form.signed32 0x48 0xc0 0xfffffff2) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2058a0 : Site 0x2058a0 (Form.add64 0x48 0xf2) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2058a3 : Site 0x2058a3 (Form.jcc 3 6) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2058a5 : Site 0x2058a5 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2058a6 : Site 0x2058a6 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip2058a7 : Site 0x2058a7 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2058a9 : Site 0x2058a9 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2058aa : Site 0x2058aa (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

macro "access_entry " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip205890
   · direct_guard [$args,*]
   direct_step ip205891
   reg_step ip205894 with [$args,*]
   direct_jcc ip205897 to 0x2058a7 else 0x205899))

macro "access_wrap " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip205899 with [$args,*]
   reg_step ip2058a0 with [$args,*]
   direct_jcc ip2058a3 to 0x2058ab else 0x2058a5))

end Kernel.Proofs.Direct.UserCopy.Access
