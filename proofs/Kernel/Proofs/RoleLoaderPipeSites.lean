import Kernel.Proofs.DirectExtra

namespace Kernel.Proofs.Direct.RoleLoader
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip2081fb : Site 0x2081fb (Form.subImm8 0x48 0xec 0x10) :=
  ⟨Form.subImm8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2081ff : Site 0x2081ff (Form.move32 0xcb) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20820a : Site 0x20820a (Form.lea 0x48 7 (.base 5 (.d8 0xd8))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20820e : Site 0x20820e (Form.lea 0x48 6 (.base 5 (.d8 0xdc))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208212 : Site 0x208212 (Form.call 0xffffa1a9) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip208217 : Site 0x208217 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20821a : Site 0x20821a (Form.jcc 5 0x50) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20821f : Site 0x20821f (Form.load32 1 (.base 5 (.d8 0xd8))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208222 : Site 0x208222 (Form.inc32 0xc1) :=
  ⟨Form.inc32_ok _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208227 : Site 0x208227 (Form.mulImm32 0x48 0xc0 0x390) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208241 : Site 0x208241 (Form.load32 1 (.base 5 (.d8 0xdc))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208244 : Site 0x208244 (Form.inc32 0xc1) :=
  ⟨Form.inc32_ok _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208246 : Site 0x208246 (Form.move32 0xda) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208248 : Site 0x208248 (Form.mulImm32 0x48 0xc0 0x390) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20825f : Site 0x20825f (Form.add8 0x48 0xc4 0x10) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

macro "loader_pipe_sub " "[" args:term,* "]" : tactic => `(tactic|
  (extra_step ip2081fb with [$args,*]
   reg_step ip2081ff with [$args,*]))

macro "loader_pipe_lea " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip20820a with [$args,*]
   reg_step ip20820e with [$args,*]
   direct_call ip208212 to 0x2023c0 return 0x208217
   · direct_guard [$args,*]))

macro "loader_pipe_test " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip208217 with [$args,*]
   direct_jcc ip20821a to 0x20826c else 0x20821c))

macro "loader_pipe_rd " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip20821f
   · direct_guard [$args,*]
   reg_step ip208222 with [$args,*]))

macro "loader_pipe_reader " "[" args:term,* "]" : tactic => `(tactic|
  (extra_step ip208227 with [$args,*]))

macro "loader_pipe_wr " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip208241
   · direct_guard [$args,*]
   reg_step ip208244 with [$args,*]
   reg_step ip208246 with [$args,*]
   extra_step ip208248 with [$args,*]))

macro "loader_pipe_rsp " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_step ip20825f))

end Kernel.Proofs.Direct.RoleLoader
