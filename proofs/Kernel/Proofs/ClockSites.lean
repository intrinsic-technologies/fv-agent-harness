import Kernel.Proofs.DirectWide

namespace Kernel.Proofs.Direct.Clock
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip208013 : Site 0x208013 (Form.load64 0x48 7 (.abs none 0 0x801020)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20801b : Site 0x20801b (Form.call 0xffffecf0) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206d10 : Site 0x206d10 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206d11 : Site 0x206d11 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206d14 : Site 0x206d14 (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206d15 : Site 0x206d15 (Form.push 0x50) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206d16 : Site 0x206d16 (Form.move 0x48 0xfb) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206d19 : Site 0x206d19 (Form.call 0x7d2) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2074f0 : Site 0x2074f0 ClockRead.form :=
  ⟨ClockRead.checked, ClockRead.stable, by decide +kernel, by intro s t; rfl⟩

theorem ip2074f2 : Site 0x2074f2 (Form.shl64 0x48 0xe2 0x20) :=
  ⟨Form.shl64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.shl64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2074f6 : Site 0x2074f6 (Form.or64 0x48 0xd0) :=
  ⟨Form.or64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.or64_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2074f9 : Site 0x2074f9 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip206d1e : Site 0x206d1e (Form.store64 0x48 0 (.rip 0x422c43)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206d25 : Site 0x206d25 (Form.store64 0x48 3 (.rip 0x422c44)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206d2c : Site 0x206d2c (Form.add8 0x48 0xc4 8) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206d30 : Site 0x206d30 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206d31 : Site 0x206d31 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206d32 : Site 0x206d32 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

macro "clock_entry " "[" args:term,* "]" : tactic => `(tactic|
  (read_step ip208013 with [$args,*]
   · direct_guard [$args,*]
   direct_call ip20801b to 0x206d10 return 0x208020
   · direct_guard [$args,*]
   direct_step ip206d10
   · direct_guard [$args,*]
   direct_step ip206d11
   direct_step ip206d14
   · direct_guard [$args,*]
   direct_step ip206d15
   · direct_guard [$args,*]
   direct_step ip206d16
   direct_call ip206d19 to 0x2074f0 return 0x206d1e
   · direct_guard [$args,*]))

macro "clock_exit " "[" args:term,* "]" : tactic => `(tactic|
  (wide_step ip2074f2
   wide_step ip2074f6
   direct_return ip2074f9 to 0x206d1e with [$args,*]
   refine Cert.store64Rip ip206d1e 0x629968 0x206d25 (by decide +kernel) (by decide) rfl ?_ ?_
   all_goals try direct_wide
   · direct_guard [$args,*]
   refine Cert.store64Rip ip206d25 0x629970 0x206d2c (by decide +kernel) (by decide) rfl ?_ ?_
   all_goals try direct_wide
   · direct_guard [$args,*]
   direct_step ip206d2c
   direct_step ip206d30
   · direct_guard [$args,*]
   direct_step ip206d31
   · direct_guard [$args,*]
   direct_return ip206d32 to 0x208020 with [$args,*]))

end Kernel.Proofs.Direct.Clock
