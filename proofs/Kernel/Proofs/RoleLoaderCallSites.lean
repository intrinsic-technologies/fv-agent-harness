import Kernel.Proofs.DirectRegs

namespace Kernel.Proofs.Direct.RoleLoader
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip2080c3 : Site 0x2080c3 (Form.xor32 0xff) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2080c5 : Site 0x2080c5 (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2080c7 : Site 0x2080c7 (Form.imm32 0xba 2) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2080cc : Site 0x2080cc (Form.imm32 0xb9 1) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2080d1 : Site 0x2080d1 (Form.call 0x11a) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2080d6 : Site 0x2080d6 (Form.imm32 0xbf 2) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2080db : Site 0x2080db (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2080dd : Site 0x2080dd (Form.xor32 0xd2) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2080df : Site 0x2080df (Form.imm32 0xb9 1) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2080e4 : Site 0x2080e4 (Form.call 0x107) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2080e9 : Site 0x2080e9 (Form.imm32 0xbf 1) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2080ee : Site 0x2080ee (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2080f0 : Site 0x2080f0 (Form.imm32 0xba 2) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2080f5 : Site 0x2080f5 (Form.imm32 0xb9 3) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2080fa : Site 0x2080fa (Form.call 0xf1) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2080ff : Site 0x2080ff (Form.imm32 0xbf 2) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208104 : Site 0x208104 (Form.imm32 0xbe 2) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208109 : Site 0x208109 (Form.imm32 0xba 1) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20810e : Site 0x20810e (Form.imm32 0xb9 1) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208113 : Site 0x208113 (Form.call 0xd8) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip208118 : Site 0x208118 (Form.imm64 0x48 0xbe 0x103ef0000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208122 : Site 0x208122 (Form.imm32 0xbf 0x20d210) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208127 : Site 0x208127 (Form.call 0xffffd584) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

macro "pipe_call_0 " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2080c3
   direct_step ip2080c5
   direct_step ip2080c7
   direct_step ip2080cc
   direct_call ip2080d1 to 0x2081f0 return 0x2080d6
   · direct_guard [$args,*]))

macro "pipe_call_1 " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2080d6
   direct_step ip2080db
   direct_step ip2080dd
   direct_step ip2080df
   direct_call ip2080e4 to 0x2081f0 return 0x2080e9
   · direct_guard [$args,*]))

macro "pipe_call_2 " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2080e9
   direct_step ip2080ee
   direct_step ip2080f0
   direct_step ip2080f5
   direct_call ip2080fa to 0x2081f0 return 0x2080ff
   · direct_guard [$args,*]))

macro "pipe_call_3 " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2080ff
   direct_step ip208104
   direct_step ip208109
   direct_step ip20810e
   direct_call ip208113 to 0x2081f0 return 0x208118
   · direct_guard [$args,*]))

macro "service_page_call " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip208118 with [$args,*]
   direct_step ip208122
   direct_call ip208127 to 0x2056b0 return 0x20812c
   · direct_guard [$args,*]))

end Kernel.Proofs.Direct.RoleLoader
