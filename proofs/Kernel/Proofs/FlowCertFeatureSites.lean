import Kernel.Proofs.DirectBytes
import Kernel.Proofs.NicExecForms
import Kernel.Proofs.NicExecGuard

namespace Kernel.Proofs.Direct.FlowCert
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip209a8e : Site 0x209a8e (Form.storeImm 0x48 (.base 5 (.d32 0xffffff60)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209a99 : Site 0x209a99 (Form.storeImm 0x48 (.base 5 (.d8 0x98)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209aa1 : Site 0x209aa1 (Form.storeImm 0x48 (.base 5 (.d8 0x90)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209aa9 : Site 0x209aa9 (Form.storeImm 0x48 (.base 5 (.d8 0x88)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209ab1 : Site 0x209ab1 (Form.storeImm 0x48 (.base 5 (.d8 0x80)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209ab9 : Site 0x209ab9 (Form.storeImm 0x48 (.base 5 (.d32 0xffffff78)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209ac4 : Site 0x209ac4 (Form.storeImm 0x48 (.base 5 (.d32 0xffffff70)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209acf : Site 0x209acf (Form.storeImm 0x48 (.base 5 (.d32 0xffffff68)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209ada : Site 0x209ada (Form.legacyStoreImm8 (.base 5 (.d32 0xffffff62)) 8) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209ae1 : Site 0x209ae1 (Form.legacyStoreImm8 (.base 5 (.d32 0xffffff71)) 0x1a) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209ae8 : Site 0x209ae8 (Form.lea 0x48 7 (.base 5 (.d32 0xffffff60))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209aef : Site 0x209aef (Form.lea 0x48 6 (.base 5 (.d32 0xfffffee0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209af6 : Site 0x209af6 (Form.imm32 0xba 0xb2d05e00) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209afb : Site 0x209afb (Form.imm32 0xb9 0x17d78400) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209b00 : Site 0x209b00 (Form.call 0x26b) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209b2a : Site 0x209b2a (Form.storeImm 0x48 (.base 5 (.d8 0xa0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209b32 : Site 0x209b32 (Form.storeImm 0x48 (.base 5 (.d8 0xd8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209b3a : Site 0x209b3a (Form.storeImm 0x48 (.base 5 (.d8 0xd0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209b42 : Site 0x209b42 (Form.storeImm 0x48 (.base 5 (.d8 0xc8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209b4a : Site 0x209b4a (Form.storeImm 0x48 (.base 5 (.d8 0xc0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209b52 : Site 0x209b52 (Form.storeImm 0x48 (.base 5 (.d8 0xb8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209b5a : Site 0x209b5a (Form.storeImm 0x48 (.base 5 (.d8 0xb0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209b62 : Site 0x209b62 (Form.storeImm 0x48 (.base 5 (.d8 0xa8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209b6a : Site 0x209b6a (Form.legacyStoreImm8 (.base 5 (.d8 0xa2)) 9) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209b6e : Site 0x209b6e (Form.legacyStoreImm8 (.base 5 (.d8 0xb1)) 0x1a) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209b72 : Site 0x209b72 (Form.legacyStoreImm32 (.base 5 (.d8 0xb4)) 0) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209b79 : Site 0x209b79 (Form.store32 0 (.base 5 (.d8 0xb8))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209b7c : Site 0x209b7c (Form.lea 0x48 7 (.base 5 (.d8 0xa0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209b80 : Site 0x209b80 (Form.lea 0x48 6 (.base 5 (.d32 0xffffff20))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209b87 : Site 0x209b87 (Form.imm32 0xba 0xb2d05e00) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209b8c : Site 0x209b8c (Form.imm32 0xb9 0x17d78400) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209b91 : Site 0x209b91 (Form.call 0x1da) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209ba6 : Site 0x209ba6 (Form.storeImm 0x48 (.base 5 (.d8 0xa0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209bae : Site 0x209bae (Form.storeImm 0x48 (.base 5 (.d8 0xd8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209bb6 : Site 0x209bb6 (Form.storeImm 0x48 (.base 5 (.d8 0xd0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209bbe : Site 0x209bbe (Form.storeImm 0x48 (.base 5 (.d8 0xc8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209bc6 : Site 0x209bc6 (Form.storeImm 0x48 (.base 5 (.d8 0xc0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209bce : Site 0x209bce (Form.storeImm 0x48 (.base 5 (.d8 0xb8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209bd6 : Site 0x209bd6 (Form.storeImm 0x48 (.base 5 (.d8 0xb0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209bde : Site 0x209bde (Form.storeImm 0x48 (.base 5 (.d8 0xa8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209be6 : Site 0x209be6 (Form.legacyStoreImm8 (.base 5 (.d8 0xa2)) 9) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209bea : Site 0x209bea (Form.legacyStoreImm8 (.base 5 (.d8 0xb1)) 0xe) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209bee : Site 0x209bee (Form.legacyStoreImm32 (.base 5 (.d8 0xb4)) 0x5dc) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209bf5 : Site 0x209bf5 (Form.legacyStoreImm32 (.base 5 (.d8 0xb8)) 0) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209bfc : Site 0x209bfc (Form.lea 0x48 7 (.base 5 (.d8 0xa0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209c00 : Site 0x209c00 (Form.lea 0x48 6 (.base 5 (.d32 0xffffff20))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209c07 : Site 0x209c07 (Form.imm32 0xba 0xb2d05e00) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209c0c : Site 0x209c0c (Form.imm32 0xb9 0x17d78400) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209c11 : Site 0x209c11 (Form.call 0x15a) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2092b0 : Site 0x2092b0 (Form.storeImm 0x48 (.base 5 (.d8 0x90)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2092b8 : Site 0x2092b8 (Form.storeImm 0x48 (.base 5 (.d8 0xc8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2092c0 : Site 0x2092c0 (Form.storeImm 0x48 (.base 5 (.d8 0xc0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2092c8 : Site 0x2092c8 (Form.storeImm 0x48 (.base 5 (.d8 0xb8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2092d0 : Site 0x2092d0 (Form.storeImm 0x48 (.base 5 (.d8 0xb0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2092d8 : Site 0x2092d8 (Form.storeImm 0x48 (.base 5 (.d8 0xa8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2092e0 : Site 0x2092e0 (Form.storeImm 0x48 (.base 5 (.d8 0xa0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2092e8 : Site 0x2092e8 (Form.storeImm 0x48 (.base 5 (.d8 0x98)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2092f0 : Site 0x2092f0 (Form.legacyStoreImm8 (.base 5 (.d8 0x92)) 9) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2092f4 : Site 0x2092f4 (Form.legacyStoreImm8 (.base 5 (.d8 0xa1)) 0x1a) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2092f8 : Site 0x2092f8 (Form.legacyStoreImm32 (.base 5 (.d8 0xa4)) 0) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2092ff : Site 0x2092ff (Form.legacyStoreImm32 (.base 5 (.d8 0xa8)) 0) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209306 : Site 0x209306 (Form.lea 0x49 2 (.base 14 (.d32 0xad05dc0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20930d : Site 0x20930d (Form.lea 0x48 7 (.base 5 (.d8 0x90))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209311 : Site 0x209311 (Form.lea 0x48 6 (.base 5 (.d32 0xffffff08))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209318 : Site 0x209318 (Form.imm32 0xb9 0x17d78400) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20931d : Site 0x20931d (Form.call 0xa4e) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

macro "guard_flow_209a8e " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip209a8e with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209a99 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209aa1 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209aa9 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209ab1 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209ab9 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209ac4 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209acf with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209ada with [Form.legacyStoreImm8,$args,*]
   · direct_guard [$args,*]
   guard_step ip209ae1 with [Form.legacyStoreImm8,$args,*]
   · direct_guard [$args,*]))

macro "guard_flow_209ae8 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip209ae8 with [$args,*]
   guard_step ip209aef with [$args,*]
   guard_step ip209af6 with [$args,*]
   guard_step ip209afb with [$args,*]
   refine NicExec.GuardCert.call ip209b00 0x209d70 0x209b05 (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
   all_goals try direct_normalize
   · direct_guard [$args,*]
   · simp [$[$args:term],*]))

macro "guard_flow_209b2a " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip209b2a with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209b32 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209b3a with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209b42 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209b4a with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209b52 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209b5a with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209b62 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209b6a with [Form.legacyStoreImm8,$args,*]
   · direct_guard [$args,*]
   guard_step ip209b6e with [Form.legacyStoreImm8,$args,*]
   · direct_guard [$args,*]
   guard_step ip209b72 with [Form.legacyStoreImm32,$args,*]
   · direct_guard [$args,*]))

macro "guard_flow_209b79 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip209b79 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209b7c with [$args,*]
   guard_step ip209b80 with [$args,*]
   guard_step ip209b87 with [$args,*]
   guard_step ip209b8c with [$args,*]
   refine NicExec.GuardCert.call ip209b91 0x209d70 0x209b96 (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
   all_goals try direct_normalize
   · direct_guard [$args,*]
   · simp [$[$args:term],*]))

macro "guard_flow_209ba6 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip209ba6 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209bae with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209bb6 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209bbe with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209bc6 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209bce with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209bd6 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209bde with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209be6 with [Form.legacyStoreImm8,$args,*]
   · direct_guard [$args,*]
   guard_step ip209bea with [Form.legacyStoreImm8,$args,*]
   · direct_guard [$args,*]
   guard_step ip209bee with [Form.legacyStoreImm32,$args,*]
   · direct_guard [$args,*]
   guard_step ip209bf5 with [Form.legacyStoreImm32,$args,*]
   · direct_guard [$args,*]))

macro "guard_flow_209bfc " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip209bfc with [$args,*]
   guard_step ip209c00 with [$args,*]
   guard_step ip209c07 with [$args,*]
   guard_step ip209c0c with [$args,*]
   refine NicExec.GuardCert.call ip209c11 0x209d70 0x209c16 (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
   all_goals try direct_normalize
   · direct_guard [$args,*]
   · simp [$[$args:term],*]))

macro "guard_flow_2092b0 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip2092b0 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip2092b8 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip2092c0 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip2092c8 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip2092d0 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip2092d8 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip2092e0 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip2092e8 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip2092f0 with [Form.legacyStoreImm8,$args,*]
   · direct_guard [$args,*]
   guard_step ip2092f4 with [Form.legacyStoreImm8,$args,*]
   · direct_guard [$args,*]
   guard_step ip2092f8 with [Form.legacyStoreImm32,$args,*]
   · direct_guard [$args,*]
   guard_step ip2092ff with [Form.legacyStoreImm32,$args,*]
   · direct_guard [$args,*]))

macro "guard_flow_209306 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip209306 with [$args,*]
   guard_step ip20930d with [$args,*]
   guard_step ip209311 with [$args,*]
   guard_step ip209318 with [$args,*]
   refine NicExec.GuardCert.call ip20931d 0x209d70 0x209322 (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
   all_goals try direct_normalize
   · direct_guard [$args,*]
   · simp [$[$args:term],*]))

end Kernel.Proofs.Direct.FlowCert
