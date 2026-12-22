import Kernel.Proofs.DirectRegs

namespace Kernel.Proofs.Direct.RandomRun
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip2068d4 : Site 0x2068d4 (Form.imm64 0x48 0xb8 0x3320646e61707865) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2068de : Site 0x2068de (Form.store64 0x48 0 (.base 5 (.d32 0xffffff30))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2068e5 : Site 0x2068e5 (Form.imm64 0x48 0xb8 0x6b20657479622d32) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2068ef : Site 0x2068ef (Form.store64 0x48 0 (.base 5 (.d32 0xffffff38))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2068f6 : Site 0x2068f6 (Form.imm32 0xb8 0x10) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2068fb : Site 0x2068fb (Form.nop [] (.sib 0 (some 0) 0 (.d8 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206900 : Site 0x206900 (Form.load32 1 (.base 0 (.d32 0x629930))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206906 : Site 0x206906 (Form.store32 1 (.sib 5 (some 0) 0 (.d32 0xffffff30))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20690d : Site 0x20690d (Form.add8 0x48 0xc0 4) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206911 : Site 0x206911 (Form.compare8 0x48 0xf8 0x30) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206915 : Site 0x206915 (Form.jcc 5 0xe9) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206917 : Site 0x206917 (Form.store64 0x48 6 (.base 5 (.d32 0xffffff70))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20691e : Site 0x20691e (Form.store32 7 (.base 5 (.d32 0xffffff60))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206924 : Site 0x206924 (Form.shr64 0x48 0xef 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206928 : Site 0x206928 (Form.store32 7 (.base 5 (.d32 0xffffff64))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20692e : Site 0x20692e (Form.storeImm 0x48 (.base 5 (.d32 0xffffff68)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206939 : Site 0x206939 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20693b : Site 0x20693b (Form.nop [] (.sib 0 (some 0) 0 (.d8 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206940 : Site 0x206940 (Form.load32 1 (.sib 5 (some 0) 2 (.d32 0xffffff30))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206947 : Site 0x206947 (Form.store32 1 (.sib 5 (some 0) 2 (.d8 0x80))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20694b : Site 0x20694b (Form.inc64 0x48 0xc0) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20694e : Site 0x20694e (Form.compare8 0x48 0xf8 0x10) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206952 : Site 0x206952 (Form.jcc 5 0xec) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

macro "random_constants " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip2068d4 with [$args,*]
   wide_step ip2068de
   · direct_guard [$args,*]
   reg_step ip2068e5 with [$args,*]
   wide_step ip2068ef
   · direct_guard [$args,*]
   direct_step ip2068f6
   direct_step ip2068fb))

macro "random_block_counter " "[" args:term,* "]" : tactic => `(tactic|
  (wide_step ip206917
   · direct_guard [$args,*]
   direct_step ip20691e
   · direct_guard [$args,*]
   reg_step ip206924 with [$args,*]
   direct_step ip206928
   · direct_guard [$args,*]
   direct_step ip20692e
   · direct_guard [$args,*]
   direct_step ip206939
   direct_step ip20693b))

end Kernel.Proofs.Direct.RandomRun
