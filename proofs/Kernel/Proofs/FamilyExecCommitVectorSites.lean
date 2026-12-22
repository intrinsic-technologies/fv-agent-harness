import Kernel.Proofs.FamilyExecPreArgvStr
import Kernel.Proofs.RoleLoaderJournalFrames

namespace Kernel.Proofs.Direct.SlotModel
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

slot_rule RoleLoader.ip201881
slot_rule RoleLoader.ip201887
slot_rule RoleLoader.ip20188d
slot_rule RoleLoader.ip20188f
slot_rule RoleLoader.ip201896
slot_rule RoleLoader.ip201899
slot_rule RoleLoader.ip20189b
slot_rule RoleLoader.ip2018a3
slot_rule RoleLoader.ip2018a5
slot_rule RoleLoader.ip2018b0
slot_rule RoleLoader.ip2018b7
slot_rule RoleLoader.ip2018ba
slot_rule RoleLoader.ip2018c1
slot_rule RoleLoader.ip2018c5
slot_rule RoleLoader.ip2018c8
theorem RoleLoader.ip2018ca : Site 0x2018ca (Direct.Form.lea32 1 (.base 0 (.d8 1))) :=
  ⟨PrepMap.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Direct.Form.lea32_local _ _, by decide +kernel, by intro s t; rfl⟩
slot_rule RoleLoader.ip2018cd
theorem RoleLoader.ip2018cf : Site 0x2018cf (Form.imm32 0xb9 1) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩
slot_rule RoleLoader.ip2018d4
slot_rule RoleLoader.ip2018d6
slot_rule RoleLoader.ip2018e4
theorem RoleLoader.ip2018e6 : Site 0x2018e6 (Form.move32 0xd2) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩
theorem RoleLoader.ip2018e8 : Site 0x2018e8 (Form.nop [] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem RoleLoader.ip2018f0 : Site 0x2018f0 (Form.inc32 0xc1) :=
  ⟨Form.inc32_ok _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩
theorem RoleLoader.ip2018f2 : Site 0x2018f2 (Form.load64 0x48 6 (.abs (some 0) 3 0x211b20)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩
theorem RoleLoader.ip2018fa : Site 0x2018fa (Form.add64 0x4c 0xf6) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩
theorem RoleLoader.ip2018fd : Site 0x2018fd (Form.store64 0x48 6 (.abs (some 1) 3 0x211c20)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩
theorem RoleLoader.ip201905 : Site 0x201905 (Form.inc64 0x48 0xc0) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩
theorem RoleLoader.ip201908 : Site 0x201908 (Form.cmp64 0x48 0xc2) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩
theorem RoleLoader.ip20190b : Site 0x20190b (Form.jcc 5 0xe3) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem RoleLoader.ip20190d : Site 0x20190d (Direct.Form.lea32 0 (.base 1 (.d8 1))) :=
  ⟨PrepMap.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Direct.Form.lea32_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem RoleLoader.ip201910 : Site 0x201910 (Direct.Form.lea32 2 (.base 1 (.d8 2))) :=
  ⟨PrepMap.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Direct.Form.lea32_local _ _, by decide +kernel, by intro s t; rfl⟩
slot_rule RoleLoader.ip201913
slot_rule RoleLoader.ip201915
theorem RoleLoader.ip201921 : Site 0x201921 (Direct.Form.lea32 0 (.base 1 (.d8 3))) :=
  ⟨PrepMap.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Direct.Form.lea32_local _ _, by decide +kernel, by intro s t; rfl⟩
slot_rule RoleLoader.ip201924
slot_rule RoleLoader.ip201930
slot_rule RoleLoader.ip201933
slot_rule RoleLoader.ip20193f
slot_rule RoleLoader.ip201943
slot_rule RoleLoader.ip201946
slot_rule RoleLoader.ip20194a
slot_rule RoleLoader.ip20194f
slot_rule RoleLoader.ip201952
slot_rule RoleLoader.ip201956
slot_rule RoleLoader.ip201959
end Kernel.Proofs.Direct.SlotModel
