import Kernel.Proofs.DirectBytes
import Kernel.Proofs.NicExecForms
import Kernel.Proofs.NicExecGuard

namespace Kernel.Proofs.Direct.FlowCert
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip2098ed : Site 0x2098ed (Form.imm32 0xbf 0x1608004) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2098f2 : Site 0x2098f2 (Form.imm32 0xbe 0x20c468) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2098f7 : Site 0x2098f7 (Form.imm32 0xba 0x10) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2098fc : Site 0x2098fc (Form.call 0xffffd55f) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209901 : Site 0x209901 (Form.imm32 0xbf 0x1608088) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209906 : Site 0x209906 (Form.imm32 0xbe 0x20c468) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20990b : Site 0x20990b (Form.imm32 0xba 0x10) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209910 : Site 0x209910 (Form.call 0xffffd54b) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20993e : Site 0x20993e (Form.storeImm 0x48 (.base 5 (.d8 0xa0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209946 : Site 0x209946 (Form.storeImm 0x48 (.base 5 (.d8 0xd8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20994e : Site 0x20994e (Form.storeImm 0x48 (.base 5 (.d8 0xd0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209956 : Site 0x209956 (Form.storeImm 0x48 (.base 5 (.d8 0xc8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20995e : Site 0x20995e (Form.storeImm 0x48 (.base 5 (.d8 0xc0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209966 : Site 0x209966 (Form.storeImm 0x48 (.base 5 (.d8 0xb8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20996e : Site 0x20996e (Form.storeImm 0x48 (.base 5 (.d8 0xb0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209976 : Site 0x209976 (Form.storeImm 0x48 (.base 5 (.d8 0xa8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20997e : Site 0x20997e (Form.legacyStoreImm8 (.base 5 (.d8 0xa2)) 9) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209982 : Site 0x209982 (Form.legacyStoreImm8 (.base 5 (.d8 0xb1)) 0x1c) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209986 : Site 0x209986 (Form.legacyStoreImm32 (.base 5 (.d8 0xb4)) 0x1608000) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20998d : Site 0x20998d (Form.legacyStoreImm32 (.base 5 (.d8 0xb8)) 0) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209994 : Site 0x209994 (Form.lea 0x48 7 (.base 5 (.d8 0xa0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209998 : Site 0x209998 (Form.lea 0x48 6 (.base 5 (.d32 0xffffff20))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20999f : Site 0x20999f (Form.imm32 0xba 0xb2d05e00) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2099a4 : Site 0x2099a4 (Form.imm32 0xb9 0x17d78400) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2099a9 : Site 0x2099a9 (Form.call 0x3c2) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

macro "guard_flow_2098ed " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip2098ed with [$args,*]
   guard_step ip2098f2 with [$args,*]
   guard_step ip2098f7 with [$args,*]
   refine NicExec.GuardCert.call ip2098fc 0x206e60 0x209901 (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
   all_goals try direct_normalize
   · direct_guard [$args,*]
   · simp [$[$args:term],*]))

macro "guard_flow_209901 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip209901 with [$args,*]
   guard_step ip209906 with [$args,*]
   guard_step ip20990b with [$args,*]
   refine NicExec.GuardCert.call ip209910 0x206e60 0x209915 (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
   all_goals try direct_normalize
   · direct_guard [$args,*]
   · simp [$[$args:term],*]))

macro "guard_flow_20993e " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip20993e with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209946 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip20994e with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209956 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip20995e with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209966 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip20996e with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209976 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip20997e with [Form.legacyStoreImm8,$args,*]
   · direct_guard [$args,*]
   guard_step ip209982 with [Form.legacyStoreImm8,$args,*]
   · direct_guard [$args,*]
   guard_step ip209986 with [Form.legacyStoreImm32,$args,*]
   · direct_guard [$args,*]
   guard_step ip20998d with [Form.legacyStoreImm32,$args,*]
   · direct_guard [$args,*]))

macro "guard_flow_209994 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip209994 with [$args,*]
   guard_step ip209998 with [$args,*]
   guard_step ip20999f with [$args,*]
   guard_step ip2099a4 with [$args,*]
   refine NicExec.GuardCert.call ip2099a9 0x209d70 0x2099ae (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
   all_goals try direct_normalize
   · direct_guard [$args,*]
   · simp [$[$args:term],*]))

end Kernel.Proofs.Direct.FlowCert
