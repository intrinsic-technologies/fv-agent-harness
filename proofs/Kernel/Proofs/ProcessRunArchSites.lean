import Kernel.Proofs.DirectRegs

namespace Kernel.Proofs.Direct.ProcessRun
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip2013a0 : Site 0x2013a0 (Form.signed32 0x48 0xc0 0xffffffea) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2013a7 : Site 0x2013a7 (Form.cmpImm32 0x48 0xfe 0x1002) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2013ae : Site 0x2013ae (Form.jcc 5 0x39) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2013b0 : Site 0x2013b0 (Form.move 0x48 0xd1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2013b3 : Site 0x2013b3 (Form.shr64 0x48 0xe9 0x2f) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2013b7 : Site 0x2013b7 (Form.jcc 5 0x30) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2013b9 : Site 0x2013b9 (Form.store64 0x48 2 (.base 7 (.d32 0x2e0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2013c0 : Site 0x2013c0 (Form.imm32 0xb8 0x20d210) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2013c8 : Site 0x2013c8 (Form.shr64 0x48 0xef 4) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2013d8 : Site 0x2013d8 (Form.jcc 5 0x10) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2013da : Site 0x2013da (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2013db : Site 0x2013db (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2013de : Site 0x2013de (Form.move 0x48 0xd7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2013e1 : Site 0x2013e1 (Form.call 0x613a) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2013e6 : Site 0x2013e6 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2013e8 : Site 0x2013e8 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2013e9 : Site 0x2013e9 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

macro "process_arch_code " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip2013a0 with [$args,*]
   reg_step ip2013a7 with [$args,*]
   direct_jcc ip2013ae to 0x2013e9 else 0x2013b0))

macro "process_arch_base " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip2013b0
   reg_step ip2013b3 with [$args,*]
   direct_jcc ip2013b7 to 0x2013e9 else 0x2013b9))

end Kernel.Proofs.Direct.ProcessRun
