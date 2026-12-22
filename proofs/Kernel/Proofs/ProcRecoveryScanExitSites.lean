import Kernel.Proofs.DirectExtra
import Kernel.Proofs.PrepMapBytes
import Kernel.Proofs.ProcessRunGuard
import Kernel.Proofs.UserAllocRunMasks

namespace Kernel.Proofs.Direct.ProcRecovery.Scan
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip20612c : Site 0x20612c (PrepCert.Form.testByte 0xc1 3) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.testByte_raw 0xc1 3 rfl rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20612f : Site 0x20612f (Form.jcc 5 0x1f) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206131 : Site 0x206131 (Form.cmp64 0x49 0xf6) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206134 : Site 0x206134 (PrepCert.Form.setByteX 0x40 2 0xc7) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.setByteX_raw 0x40 2 0xc7 (by unfold RexPrefix; decide) rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip206138 : Site 0x206138 (Form.add8 0x49 0xc4 0x38) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20613c : Site 0x20613c (Form.lea 0x4b 1 (.sib 8 (some 14) 0 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206140 : Site 0x206140 (Form.inc64 0x48 0xc1) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206143 : Site 0x206143 (Form.inc64 0x49 0xc6) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206146 : Site 0x206146 (Form.compare8 0x48 0xf9 1) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20614a : Site 0x20614a (Form.jcc32 5 0xffffff3e) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206150 : Site 0x206150 (ProcessRun.cmpDword (.base 5 (.d8 0xd0)) 0) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    ProcessRun.cmpDword_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip206154 : Site 0x206154 (PrepCert.Form.setByte 4 0xc1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.setByte_raw 4 0xc1 rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip206157 : Site 0x206157 (ProcessRun.cmpDword (.base 5 (.d8 0xc8)) 0) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    ProcessRun.cmpDword_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20615b : Site 0x20615b (PrepCert.Form.setByte 4 0xc2) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.setByte_raw 4 0xc2 rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20615e : Site 0x20615e (Form.load64 0x48 6 (.base 5 (.d8 0xc0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206162 : Site 0x206162 (Form.addImm32 0x48 0xc6 0xfff) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206169 : Site 0x206169 (UserAlloc.and64Imm32 0x48 0xe6 0xfffff000) :=
  ⟨UserAlloc.and64Imm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip206170 : Site 0x206170 (PrepCert.Form.orBytesX 0x40 0xf9) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.orBytesX_raw 0x40 0xf9 (by unfold RexPrefix; decide) rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip206173 : Site 0x206173 (PrepCert.Form.orBytes 0xd1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.orBytes_raw 0xd1 rfl (by decide) (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip206175 : Site 0x206175 (Form.load64 0x4c 6 (.base 5 (.d8 0x98))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206179 : Site 0x206179 (Form.jmp8 7) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206182 : Site 0x206182 (PrepCert.Form.testByte 0xc1 1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.testByte_raw 0xc1 1 rfl rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip206185 : Site 0x206185 (Form.jcc 5 0x11) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206187 : Site 0x206187 (Form.load64 0x48 1 (.base 5 (.d8 0xb8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20618b : Site 0x20618b (Form.store64 0x48 1 (.base 0 .none)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20618e : Site 0x20618e (Form.store64 0x48 6 (.base 0 (.d8 8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206192 : Site 0x206192 (Form.store32X 0x44 6 (.base 0 (.d8 0x10))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206196 : Site 0x206196 (Form.xor32 0xdb) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.ProcRecovery.Scan
