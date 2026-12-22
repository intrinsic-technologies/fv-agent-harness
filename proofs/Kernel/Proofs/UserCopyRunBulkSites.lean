import Kernel.Proofs.DirectExtra

namespace Kernel.Proofs.Direct.UserCopy.Bulk
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip20597d : Site 0x20597d (Form.subImm8 0x48 0xec 0x18) :=
  ⟨Form.subImm8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205981 : Site 0x205981 (Form.move 0x48 0xcb) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205984 : Site 0x205984 (Form.move 0x49 0xd6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205987 : Site 0x205987 (Form.move 0x49 0xf7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20598a : Site 0x20598a (Form.test64 0x48 0xc9) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20598d : Site 0x20598d (Form.jcc 4 0x44) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205b9d : Site 0x205b9d (Form.subImm8 0x48 0xec 0x18) :=
  ⟨Form.subImm8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205ba1 : Site 0x205ba1 (Form.move 0x48 0xcb) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205ba4 : Site 0x205ba4 (Form.move 0x49 0xd6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205ba7 : Site 0x205ba7 (Form.move 0x49 0xf7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205baa : Site 0x205baa (Form.test64 0x48 0xc9) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205bad : Site 0x205bad (Form.jcc 4 0x47) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20598f : Site 0x20598f (Form.move 0x4c 0xf2) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205992 : Site 0x205992 (Form.storeImm 0x48 (.base 5 (.d8 0xd0)) 0xfffffff2) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20599a : Site 0x20599a (Form.add64 0x48 0xda) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20599d : Site 0x20599d (Form.jcc32 2 0xbc) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205baf : Site 0x205baf (Form.move 0x4c 0xfa) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205bb2 : Site 0x205bb2 (Form.storeImm 0x48 (.base 5 (.d8 0xd0)) 0xfffffff2) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205bba : Site 0x205bba (Form.add64 0x48 0xda) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205bbd : Site 0x205bbd (Form.jcc32 2 0xcc) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205a5f : Site 0x205a5f (Form.load64 0x48 0 (.base 5 (.d8 0xd0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205a63 : Site 0x205a63 (Form.add8 0x48 0xc4 0x18) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205c8f : Site 0x205c8f (Form.load64 0x48 0 (.base 5 (.d8 0xd0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205c93 : Site 0x205c93 (Form.add8 0x48 0xc4 0x18) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

macro "from_start " "[" args:term,* "]" : tactic => `(tactic|
  (extra_step ip20597d with [$args,*]
   direct_step ip205981
   direct_step ip205984
   direct_step ip205987
   reg_step ip20598a with [$args,*]
   direct_jcc ip20598d to 0x2059d3 else 0x20598f))

macro "to_start " "[" args:term,* "]" : tactic => `(tactic|
  (extra_step ip205b9d with [$args,*]
   direct_step ip205ba1
   direct_step ip205ba4
   direct_step ip205ba7
   reg_step ip205baa with [$args,*]
   direct_jcc ip205bad to 0x205bf6 else 0x205baf))

macro "from_range " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip20598f
   direct_step ip205992
   · direct_guard [$args,*]
   reg_step ip20599a with [$args,*]
   direct_jcc32 ip20599d to 0x205a5f else 0x2059a3))

macro "to_range " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip205baf
   direct_step ip205bb2
   · direct_guard [$args,*]
   reg_step ip205bba with [$args,*]
   direct_jcc32 ip205bbd to 0x205c8f else 0x205bc3))

macro "from_end " "[" args:term,* "]" : tactic => `(tactic|
  (read_step ip205a5f with [$args,*]
   · direct_guard [$args,*]
   direct_step ip205a63))

macro "to_end " "[" args:term,* "]" : tactic => `(tactic|
  (read_step ip205c8f with [$args,*]
   · direct_guard [$args,*]
   direct_step ip205c93))

end Kernel.Proofs.Direct.UserCopy.Bulk
