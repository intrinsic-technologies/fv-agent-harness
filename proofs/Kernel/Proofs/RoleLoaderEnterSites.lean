import Kernel.Proofs.DirectExtra

namespace Kernel.Proofs.Direct.RoleLoader
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip208040 : Site 0x208040 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip208041 : Site 0x208041 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208044 : Site 0x208044 (Form.imm32 0xbe 0x802000) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208049 : Site 0x208049 (Form.imm32 0xba 0x20c4ef) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20804e : Site 0x20804e (Form.xor32 0xff) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip208050 : Site 0x208050 (Form.imm32 0xb9 1) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208055 : Site 0x208055 (Form.imm32X 0x41 0xb8 1) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20805e : Site 0x20805e (Form.call 0x10d) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip208063 : Site 0x208063 (Form.imm32 0xbe 0x802010) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208068 : Site 0x208068 (Form.imm32 0xba 0x20c3d8) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20806d : Site 0x20806d (Form.imm32 0xbf 1) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208072 : Site 0x208072 (Form.imm32 0xb9 2) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20807a : Site 0x20807a (Form.imm32X 0x41 0xb9 1) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208080 : Site 0x208080 (Form.call 0xeb) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip208085 : Site 0x208085 (Form.imm32 0xbe 0x802030) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20808a : Site 0x20808a (Form.imm32 0xba 0x20c463) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20808f : Site 0x20808f (Form.imm32 0xbf 2) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208094 : Site 0x208094 (Form.imm32 0xb9 3) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20809f : Site 0x20809f (Form.call 0xcc) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

macro "loader_enter " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip208040
   · direct_guard [$args,*]
   direct_step ip208041))

macro "loader_service " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip208044
   direct_step ip208049
   direct_step ip20804e
   direct_step ip208050
   extra_step ip208055 with [$args,*]))

macro "loader_service_call " "[" args:term,* "]" : tactic => `(tactic|
  (direct_call ip20805e to 0x208170 return 0x208063
   · direct_guard [$args,*]))

macro "loader_tools " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_step ip208063
   direct_step ip208068
   direct_step ip20806d
   direct_step ip208072))

macro "loader_tools_call " "[" args:term,* "]" : tactic => `(tactic|
  (extra_step ip20807a with [$args,*]
   direct_call ip208080 to 0x208170 return 0x208085
   · direct_guard [$args,*]))

macro "loader_core " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_step ip208085
   direct_step ip20808a
   direct_step ip20808f
   direct_step ip208094))

macro "loader_core_call " "[" args:term,* "]" : tactic => `(tactic|
  (direct_call ip20809f to 0x208170 return 0x2080a4
   · direct_guard [$args,*]))

end Kernel.Proofs.Direct.RoleLoader
