import Kernel.Proofs.Guard

namespace Kernel.Proofs.Direct.Rng
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip208000 : Site 0x208000 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip208001 : Site 0x208001 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208004 : Site 0x208004 (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip208005 : Site 0x208005 (Form.push 0x50) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip208006 : Site 0x208006 (Form.move 0x48 0xfb) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208009 : Site 0x208009 (Form.imm32 0xbf 0x801000) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20800e : Site 0x20800e (Form.call 0xffffe78d) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2067a0 : Site 0x2067a0 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2067a1 : Site 0x2067a1 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2067a4 : Site 0x2067a4 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2067a6 : Site 0x2067a6 (Form.nop [0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2067b0 : Site 0x2067b0 (Form.load32 1 (.sib 7 (some 0) 0 .none)) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2067b3 : Site 0x2067b3 (Form.store32 1 (.base 0 (.d32 0x629940))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2067b9 : Site 0x2067b9 (Form.add8 0x48 0xc0 4) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2067bd : Site 0x2067bd (Form.compare8 0x48 0xf8 0x20) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2067c1 : Site 0x2067c1 (Form.jcc 5 0xed) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2067c3 : Site 0x2067c3 (Form.storeImm 0x48 (.rip 0x423192) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2067ce : Site 0x2067ce (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2067cf : Site 0x2067cf (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

macro "rng_entry " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip208000
   · direct_guard [$args,*]
   direct_step ip208001
   direct_step ip208004
   · direct_guard [$args,*]
   direct_step ip208005
   · direct_guard [$args,*]
   direct_step ip208006
   direct_step ip208009
   direct_call ip20800e to 0x2067a0 return 0x208013
   · direct_guard [$args,*]
   direct_step ip2067a0
   · direct_guard [$args,*]
   direct_step ip2067a1
   direct_step ip2067a4
   direct_step ip2067a6))

macro "rng_cycle " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2067b0
   · direct_guard [$args,*]
   direct_step ip2067b3
   · direct_guard [$args,*]
   direct_step ip2067b9
   direct_step ip2067bd
   direct_jcc ip2067c1 to 0x2067b0 else 0x2067c3))

macro "rng_reset " "[" args:term,* "]" : tactic => `(tactic|
  (refine Cert.storeRip ip2067c3 0x629960 0x2067ce 0 (by decide +kernel) (by decide) (by decide +kernel) rfl ?_ ?_
   · direct_guard [$args,*]))

macro "rng_restore " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2067ce
   · direct_guard [$args,*]
   direct_step ip2067cf
   · direct_guard [$args,*]))

end Kernel.Proofs.Direct.Rng
