import Kernel.Proofs.DirectExtra

namespace Kernel.Proofs.Direct.RoleLoader
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip2015e0 : Site 0x2015e0 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2015e1 : Site 0x2015e1 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2015e4 : Site 0x2015e4 (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2015e6 : Site 0x2015e6 (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2015e7 : Site 0x2015e7 (Form.subImm8 0x48 0xec 0x30) :=
  ⟨Form.subImm8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2015eb : Site 0x2015eb (Form.move 0x49 0xce) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2015ee : Site 0x2015ee (Form.move 0x48 0xfb) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2015f1 : Site 0x2015f1 (Form.storeImm 0x48 (.base 5 (.d8 0xd8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2015f9 : Site 0x2015f9 (Form.store64 0x48 6 (.base 5 (.d8 0xe0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2015fd : Site 0x2015fd (Form.store64 0x48 2 (.base 5 (.d8 0xe8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201601 : Site 0x201601 (Form.lea 0x48 7 (.base 5 (.d8 0xd8))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201605 : Site 0x201605 (Form.lea 0x48 6 (.base 5 (.d8 0xc0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201609 : Site 0x201609 (Form.call 0x48f2) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2016c0 : Site 0x2016c0 (Form.add8 0x48 0xc4 0x30) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2016c4 : Site 0x2016c4 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2016c5 : Site 0x2016c5 (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2016c7 : Site 0x2016c7 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2016c8 : Site 0x2016c8 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

macro "loader_image_push " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2015e0
   · direct_guard [$args,*]
   direct_step ip2015e1
   reg_step ip2015e4 with [$args,*]
   · direct_guard [$args,*]
   direct_step ip2015e6
   · direct_guard [$args,*]
   extra_step ip2015e7 with [$args,*]
   direct_step ip2015eb
   direct_step ip2015ee))

macro "loader_image_src " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2015f1
   · direct_guard [$args,*]
   wide_step ip2015f9
   · direct_guard [$args,*]
   wide_step ip2015fd
   · direct_guard [$args,*]
   reg_step ip201601 with [$args,*]
   reg_step ip201605 with [$args,*]
   direct_call ip201609 to 0x205f00 return 0x20160e
   · direct_guard [$args,*]))

end Kernel.Proofs.Direct.RoleLoader
