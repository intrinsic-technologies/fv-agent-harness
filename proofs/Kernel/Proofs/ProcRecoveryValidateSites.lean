import Kernel.Proofs.ProcessRunGuard
import Kernel.Proofs.UserCopyRunStack
import Kernel.Proofs.BranchJump
import Kernel.Proofs.RegisterExtra

namespace Kernel.Proofs.Direct.ProcRecovery.Validate
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem pushes : UserCopy.SaveSites 0x205f00 := by constructor <;> decide +kernel

theorem pops : UserCopy.PopSites 0x20619f := by constructor <;> decide +kernel

theorem ip205f0d : Site 0x205f0d (Form.subImm8 0x48 0xec 0x48) :=
  ⟨Form.subImm8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205f11 : Site 0x205f11 (Form.signed32 0x48 0xc3 0xfffffff8) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205f18 : Site 0x205f18 (Form.cmpMem8 0x48 (.base 7 (.d8 0x10)) 0x40) :=
  ⟨Form.cmpMem8_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205f1d : Site 0x205f1d (Form.jcc32 2 0x275) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205f23 : Site 0x205f23 (Form.move 0x49 0xf5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205f26 : Site 0x205f26 (ProcessRun.cmpDword (.base 7 .none) 0) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    ProcessRun.cmpDword_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip205f29 : Site 0x205f29 (Form.jcc 4 0x22) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205f2b : Site 0x205f2b (Form.move 0x49 0xff) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205f2e : Site 0x205f2e (Form.load32 7 (.base 7 (.d8 4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205f31 : Site 0x205f31 (Form.imm32 0xba 0x629580) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205f36 : Site 0x205f36 (Form.imm32 0xb9 0x40) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205f3b : Site 0x205f3b (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip205f3d : Site 0x205f3d (Form.call 0xffffd43e) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip205f42 : Site 0x205f42 (Form.compare8 0x48 0xf8 0x40) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205f46 : Site 0x205f46 (Form.jcc 4 0x36) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205f48 : Site 0x205f48 (Form.jmp32 0x24b) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip205f4d : Site 0x205f4d (Form.move 0x49 0xff) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205f50 : Site 0x205f50 (Form.load64 0x48 0 (.base 7 (.d8 8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205f54 : Site 0x205f54 (Form.move 0x48 0xc1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205f57 : Site 0x205f57 (Form.shr64 0x48 0xe9 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205f5b : Site 0x205f5b (Form.imm64 0x48 0xbe 0xffff800000000000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205f65 : Site 0x205f65 (Form.add64 0x48 0xc6) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205f68 : Site 0x205f68 (Form.test64 0x48 0xc9) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205f6b : Site 0x205f6b (Form.cmov64 0x48 4 0xf0) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205f6f : Site 0x205f6f (Form.imm32 0xbf 0x629580) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205f74 : Site 0x205f74 (Form.imm32 0xba 0x40) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205f79 : Site 0x205f79 (Form.call 0xee2) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206198 : Site 0x206198 (Form.move 0x48 0xd8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20619b : Site 0x20619b (Form.add8 0x48 0xc4 0x48) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.ProcRecovery.Validate
