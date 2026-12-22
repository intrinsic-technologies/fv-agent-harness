import Kernel.Proofs.DirectExtra
import Kernel.Proofs.GprFamilyRegs
import Kernel.Proofs.ImmediateFamily

namespace Kernel.Proofs.Direct.RoleLoader
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip201881 : Site 0x201881 (Form.load32 0 (.rip 0xf289)) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201887 : Site 0x201887 (Form.load32 2 (.rip 0xf287)) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20188d : Site 0x20188d (Form.add32 0xc2) :=
  ⟨Form.add32_ok _ rfl, Form.add32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20188f : Site 0x20188f (Form.store64 0x48 0 (.rip 0x1038a)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201896 : Site 0x201896 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201899 : Site 0x201899 (Form.jcc 4 0x34) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20189b : Site 0x20189b (Form.lea 0x48 1 (.abs (some 0) 3 0)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2018a3 : Site 0x2018a3 (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2018a5 : Site 0x2018a5 (Form.nop [0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2018b0 : Site 0x2018b0 (Form.load64 0x48 7 (.base 6 (.d32 0x211b20))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2018b7 : Site 0x2018b7 (Form.add64 0x4c 0xf7) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2018ba : Site 0x2018ba (Form.store64 0x48 7 (.base 6 (.d32 0x211c28))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2018c1 : Site 0x2018c1 (Form.add8 0x48 0xc6 8) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2018c5 : Site 0x2018c5 (Form.cmp64 0x48 0xf1) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2018c8 : Site 0x2018c8 (Form.jcc 5 0xe6) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2018ca : Site 0x2018ca (Form.lea32 1 (.base 0 (.d8 1))) :=
  ⟨Form.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.lea32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2018cd : Site 0x2018cd (Form.jmp8 5) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2018d4 : Site 0x2018d4 (Form.move32 0xce) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2018d6 : Site 0x2018d6 (Form.storeImm 0x48 (.abs (some 6) 3 0x211c20) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2018e2 : Site 0x2018e2 (Form.cmpReg32 0xd0) :=
  ⟨Form.cmpReg32_ok _ rfl, Form.cmpReg32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2018e4 : Site 0x2018e4 (Form.jcc 3 0x27) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20190d : Site 0x20190d (Form.lea32 0 (.base 1 (.d8 1))) :=
  ⟨Form.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.lea32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201910 : Site 0x201910 (Form.lea32 2 (.base 1 (.d8 2))) :=
  ⟨Form.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.lea32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201913 : Site 0x201913 (Form.move32 0xc0) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201915 : Site 0x201915 (Form.storeImm 0x48 (.abs (some 0) 3 0x211c20) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201921 : Site 0x201921 (Form.lea32 0 (.base 1 (.d8 3))) :=
  ⟨Form.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.lea32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201924 : Site 0x201924 (Form.storeImm 0x48 (.abs (some 2) 3 0x211c20) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201930 : Site 0x201930 (Form.imm83 .add .legacy 0xc1 4) :=
  ⟨Form.imm83_ok _ _ _ _ (by decide) (by decide) (by decide), Form.imm83_local _ _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201933 : Site 0x201933 (Form.storeImm 0x48 (.abs (some 0) 3 0x211c20) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20193f : Site 0x20193f (Form.shl64 0x48 0xe1 3) :=
  ⟨Form.shl64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.shl64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201943 : Site 0x201943 (Form.sub64 0x49 0xce) :=
  ⟨Form.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.sub64_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201946 : Site 0x201946 (Form.imm83 .band (.wide 0x49) 0xe6 0xf0) :=
  ⟨Form.imm83_ok _ _ _ _ (by decide) (by decide) (by decide), Form.imm83_local _ _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20194a : Site 0x20194a (Form.imm32 0xba 0x211c20) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20194f : Site 0x20194f (Form.move 0x48 0xdf) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201952 : Site 0x201952 (Form.store64 0x4c 6 (.base 5 (.d8 0xd0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201956 : Site 0x201956 (Form.move 0x4c 0xf6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201959 : Site 0x201959 (Form.call 0x4232) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.RoleLoader
