import Kernel.Proofs.DirectBytes
import Kernel.Proofs.ReadFamilyWord
import Kernel.Proofs.NicBarRxStores
import Kernel.Proofs.NicExecForms
import Kernel.Proofs.NicExecGuard

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip208f24 : Site 0x208f24 (Form.storeImm 0x48 (.base 5 (.d8 0x90)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208f2c : Site 0x208f2c (Form.storeImm 0x48 (.base 5 (.d8 0xc8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208f34 : Site 0x208f34 (Form.storeImm 0x48 (.base 5 (.d8 0xc0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208f3c : Site 0x208f3c (Form.storeImm 0x48 (.base 5 (.d8 0xb8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208f44 : Site 0x208f44 (Form.storeImm 0x48 (.base 5 (.d8 0xb0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208f4c : Site 0x208f4c (Form.storeImm 0x48 (.base 5 (.d8 0xa8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208f54 : Site 0x208f54 (Form.storeImm 0x48 (.base 5 (.d8 0xa0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208f5c : Site 0x208f5c (Form.storeImm 0x48 (.base 5 (.d8 0x98)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208f64 : Site 0x208f64 (Form.legacyStoreImm8 (.base 5 (.d8 0x92)) 3) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208f68 : Site 0x208f68 (Form.legacyStoreImm8 (.base 5 (.d8 0x95)) 2) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208f6c : Site 0x208f6c (Form.legacyStoreImm16 (.base 5 (.d8 0x96)) 0x100) :=
  ⟨Form.legacyStoreImm16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm16_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208f72 : Site 0x208f72 (Form.legacyStoreImm32 (.base 5 (.d8 0x98)) 0xffffffff) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208f79 : Site 0x208f79 (Form.storeImm 0x48 (.base 5 (.d8 0x9c)) 0x1603000) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208f81 : Site 0x208f81 (Form.lea 0x48 7 (.base 5 (.d8 0x90))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208f85 : Site 0x208f85 (Form.lea 0x48 6 (.base 5 (.d32 0xffffff08))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208f8c : Site 0x208f8c (Form.call 0xf9f) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip208fab : Site 0x208fab (Form.storeImm 0x48 (.base 5 (.d8 0x93)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208fb3 : Site 0x208fb3 (Form.storeImm 0x48 (.base 5 (.d8 0x9b)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208fbb : Site 0x208fbb (Form.storeImm 0x48 (.base 5 (.d8 0xa3)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208fc3 : Site 0x208fc3 (Form.storeImm 0x48 (.base 5 (.d8 0xc8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208fcb : Site 0x208fcb (Form.storeImm 0x48 (.base 5 (.d8 0xc3)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208fd3 : Site 0x208fd3 (Form.storeImm 0x48 (.base 5 (.d8 0xbb)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208fdb : Site 0x208fdb (Form.storeImm 0x48 (.base 5 (.d8 0xb3)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208fe3 : Site 0x208fe3 (Form.storeImm 0x48 (.base 5 (.d8 0xab)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208feb : Site 0x208feb (Form.legacyStoreImm16 (.base 5 (.d8 0x90)) 0) :=
  ⟨Form.legacyStoreImm16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm16_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208ff1 : Site 0x208ff1 (Form.legacyStoreImm8 (.base 5 (.d8 0x92)) 1) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208ff5 : Site 0x208ff5 (Form.legacyStoreImm8 (.base 5 (.d8 0x94)) 0x20) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208ff9 : Site 0x208ff9 (Form.legacyStoreImm16 (.base 5 (.d8 0x96)) 0x101) :=
  ⟨Form.legacyStoreImm16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm16_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208fff : Site 0x208fff (Form.read16 0 (.base 5 (.d32 0xffffff10))) :=
  ⟨Form.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.read16_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20900a : Site 0x20900a (Form.legacyStoreImm16 (.base 5 (.d8 0x9a)) 0x100) :=
  ⟨Form.legacyStoreImm16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm16_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209010 : Site 0x209010 (Form.storeImm 0x48 (.base 5 (.d8 0x9c)) 0x1604000) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209018 : Site 0x209018 (Form.lea 0x48 7 (.base 5 (.d8 0x90))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20901c : Site 0x20901c (Form.lea 0x48 6 (.base 5 (.d32 0xffffff08))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209023 : Site 0x209023 (Form.call 0xf08) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209030 : Site 0x209030 (Form.storeImm 0x48 (.base 5 (.d8 0x90)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209038 : Site 0x209038 (Form.storeImm 0x48 (.base 5 (.d8 0xc8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209040 : Site 0x209040 (Form.storeImm 0x48 (.base 5 (.d8 0xc0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209048 : Site 0x209048 (Form.storeImm 0x48 (.base 5 (.d8 0xb8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209050 : Site 0x209050 (Form.storeImm 0x48 (.base 5 (.d8 0xb0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209058 : Site 0x209058 (Form.storeImm 0x48 (.base 5 (.d8 0xa8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209060 : Site 0x209060 (Form.storeImm 0x48 (.base 5 (.d8 0xa0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209068 : Site 0x209068 (Form.storeImm 0x48 (.base 5 (.d8 0x98)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209070 : Site 0x209070 (Form.legacyStoreImm8 (.base 5 (.d8 0x92)) 3) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209074 : Site 0x209074 (Form.legacyStoreImm8 (.base 5 (.d8 0x95)) 4) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209078 : Site 0x209078 (Form.legacyStoreImm16 (.base 5 (.d8 0x96)) 0x100) :=
  ⟨Form.legacyStoreImm16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm16_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20907e : Site 0x20907e (Form.legacyStoreImm32 (.base 5 (.d8 0x98)) 0xffffffff) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209085 : Site 0x209085 (Form.storeImm 0x48 (.base 5 (.d8 0x9c)) 0x1605000) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20908d : Site 0x20908d (Form.lea 0x48 7 (.base 5 (.d8 0x90))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209091 : Site 0x209091 (Form.lea 0x48 6 (.base 5 (.d32 0xffffff08))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209098 : Site 0x209098 (Form.call 0xe93) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2090b7 : Site 0x2090b7 (Form.storeImm 0x48 (.base 5 (.d8 0x93)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2090bf : Site 0x2090bf (Form.storeImm 0x48 (.base 5 (.d8 0x9b)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2090c7 : Site 0x2090c7 (Form.storeImm 0x48 (.base 5 (.d8 0xa3)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2090cf : Site 0x2090cf (Form.storeImm 0x48 (.base 5 (.d8 0xc8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2090d7 : Site 0x2090d7 (Form.storeImm 0x48 (.base 5 (.d8 0xc3)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2090df : Site 0x2090df (Form.storeImm 0x48 (.base 5 (.d8 0xbb)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2090e7 : Site 0x2090e7 (Form.storeImm 0x48 (.base 5 (.d8 0xb3)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2090ef : Site 0x2090ef (Form.storeImm 0x48 (.base 5 (.d8 0xab)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2090f7 : Site 0x2090f7 (Form.legacyStoreImm16 (.base 5 (.d8 0x90)) 0) :=
  ⟨Form.legacyStoreImm16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm16_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2090fd : Site 0x2090fd (Form.legacyStoreImm8 (.base 5 (.d8 0x92)) 1) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209101 : Site 0x209101 (Form.legacyStoreImm8 (.base 5 (.d8 0x94)) 0x40) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209105 : Site 0x209105 (Form.legacyStoreImm16 (.base 5 (.d8 0x96)) 0x101) :=
  ⟨Form.legacyStoreImm16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm16_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20910b : Site 0x20910b (Form.read16 0 (.base 5 (.d32 0xffffff10))) :=
  ⟨Form.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.read16_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209116 : Site 0x209116 (Form.legacyStoreImm16 (.base 5 (.d8 0x9a)) 0x100) :=
  ⟨Form.legacyStoreImm16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm16_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20911c : Site 0x20911c (Form.storeImm 0x48 (.base 5 (.d8 0x9c)) 0x1606000) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209124 : Site 0x209124 (Form.lea 0x48 7 (.base 5 (.d8 0x90))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209128 : Site 0x209128 (Form.lea 0x48 6 (.base 5 (.d32 0xffffff08))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20912f : Site 0x20912f (Form.call 0xdfc) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

macro "guard_flow_208f24 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip208f24 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip208f2c with [$args,*]
   · direct_guard [$args,*]
   guard_step ip208f34 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip208f3c with [$args,*]
   · direct_guard [$args,*]
   guard_step ip208f44 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip208f4c with [$args,*]
   · direct_guard [$args,*]
   guard_step ip208f54 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip208f5c with [$args,*]
   · direct_guard [$args,*]))

macro "guard_flow_208f64 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip208f64 with [Form.legacyStoreImm8,$args,*]
   · direct_guard [$args,*]
   guard_step ip208f68 with [Form.legacyStoreImm8,$args,*]
   · direct_guard [$args,*]
   guard_step ip208f6c with [Form.legacyStoreImm16,$args,*]
   · direct_guard [$args,*]
   guard_step ip208f72 with [Form.legacyStoreImm32,$args,*]
   · direct_guard [$args,*]
   guard_step ip208f79 with [$args,*]
   · direct_guard [$args,*]))

macro "guard_flow_208f81 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip208f81 with [$args,*]
   guard_step ip208f85 with [$args,*]
   refine NicExec.GuardCert.call ip208f8c 0x209f30 0x208f91 (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
   all_goals try direct_normalize
   · direct_guard [$args,*]
   · simp [$[$args:term],*]))

macro "guard_flow_208fab " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip208fab with [$args,*]
   · direct_guard [$args,*]
   guard_step ip208fb3 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip208fbb with [$args,*]
   · direct_guard [$args,*]
   guard_step ip208fc3 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip208fcb with [$args,*]
   · direct_guard [$args,*]
   guard_step ip208fd3 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip208fdb with [$args,*]
   · direct_guard [$args,*]
   guard_step ip208fe3 with [$args,*]
   · direct_guard [$args,*]))

macro "guard_flow_208feb " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip208feb with [Form.legacyStoreImm16,$args,*]
   · direct_guard [$args,*]
   guard_step ip208ff1 with [Form.legacyStoreImm8,$args,*]
   · direct_guard [$args,*]
   guard_step ip208ff5 with [Form.legacyStoreImm8,$args,*]
   · direct_guard [$args,*]
   guard_step ip208ff9 with [Form.legacyStoreImm16,$args,*]
   · direct_guard [$args,*]))

macro "guard_flow_208fff " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip208fff with [$args,*]
   · direct_guard [$args,*]))

macro "guard_flow_20900a " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip20900a with [Form.legacyStoreImm16,$args,*]
   · direct_guard [$args,*]
   guard_step ip209010 with [$args,*]
   · direct_guard [$args,*]))

macro "guard_flow_209018 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip209018 with [$args,*]
   guard_step ip20901c with [$args,*]
   refine NicExec.GuardCert.call ip209023 0x209f30 0x209028 (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
   all_goals try direct_normalize
   · direct_guard [$args,*]
   · simp [$[$args:term],*]))

macro "guard_flow_209030 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip209030 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209038 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209040 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209048 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209050 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209058 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209060 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209068 with [$args,*]
   · direct_guard [$args,*]))

macro "guard_flow_209070 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip209070 with [Form.legacyStoreImm8,$args,*]
   · direct_guard [$args,*]
   guard_step ip209074 with [Form.legacyStoreImm8,$args,*]
   · direct_guard [$args,*]
   guard_step ip209078 with [Form.legacyStoreImm16,$args,*]
   · direct_guard [$args,*]
   guard_step ip20907e with [Form.legacyStoreImm32,$args,*]
   · direct_guard [$args,*]
   guard_step ip209085 with [$args,*]
   · direct_guard [$args,*]))

macro "guard_flow_20908d " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip20908d with [$args,*]
   guard_step ip209091 with [$args,*]
   refine NicExec.GuardCert.call ip209098 0x209f30 0x20909d (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
   all_goals try direct_normalize
   · direct_guard [$args,*]
   · simp [$[$args:term],*]))

macro "guard_flow_2090b7 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip2090b7 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip2090bf with [$args,*]
   · direct_guard [$args,*]
   guard_step ip2090c7 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip2090cf with [$args,*]
   · direct_guard [$args,*]
   guard_step ip2090d7 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip2090df with [$args,*]
   · direct_guard [$args,*]
   guard_step ip2090e7 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip2090ef with [$args,*]
   · direct_guard [$args,*]))

macro "guard_flow_2090f7 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip2090f7 with [Form.legacyStoreImm16,$args,*]
   · direct_guard [$args,*]
   guard_step ip2090fd with [Form.legacyStoreImm8,$args,*]
   · direct_guard [$args,*]
   guard_step ip209101 with [Form.legacyStoreImm8,$args,*]
   · direct_guard [$args,*]
   guard_step ip209105 with [Form.legacyStoreImm16,$args,*]
   · direct_guard [$args,*]))

macro "guard_flow_20910b " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip20910b with [$args,*]
   · direct_guard [$args,*]))

macro "guard_flow_209116 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip209116 with [Form.legacyStoreImm16,$args,*]
   · direct_guard [$args,*]
   guard_step ip20911c with [$args,*]
   · direct_guard [$args,*]))

macro "guard_flow_209124 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip209124 with [$args,*]
   guard_step ip209128 with [$args,*]
   refine NicExec.GuardCert.call ip20912f 0x209f30 0x209134 (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
   all_goals try direct_normalize
   · direct_guard [$args,*]
   · simp [$[$args:term],*]))

theorem ip209006 : Site 0x209006 (NicBar.store16 0 (.base 5 (.d8 0x98))) :=
  ⟨NicBar.store16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
   Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by intro s t; rfl⟩

theorem ip209112 : Site 0x209112 (NicBar.store16 0 (.base 5 (.d8 0x98))) :=
  ⟨NicBar.store16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
   Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.NicExec.Queue
