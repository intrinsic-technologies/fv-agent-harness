import Kernel.Proofs.DirectExtra
import Kernel.Proofs.PrepPciRegs
import Kernel.Proofs.PrepParamsByteRegs

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip2064c3 : Site 0x2064c3 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2064c5 : Site 0x2064c5 (Form.store64 0x48 0 (.base 5 (.d8 0xd0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2064c9 : Site 0x2064c9 (Form.jmp8 8) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2064cb : Site 0x2064cb (Form.storeImm 0x48 (.base 5 (.d8 0xd0)) 0xfffffff4) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2064d3 : Site 0x2064d3 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2064d5 : Site 0x2064d5 (Form.load64 0x48 2 (.base 5 (.d8 0xd0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2064d9 : Site 0x2064d9 (Form.test64 0x48 0xd2) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2064dc : Site 0x2064dc (PrepCert.Form.setByte 5 0xc0) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.setByte_raw 5 0xc0 rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2064df : Site 0x2064df (Form.load64 0x48 1 (.base 5 (.d8 0xc0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2064e3 : Site 0x2064e3 (Form.cmov64 0x48 5 0xca) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2064e7 : Site 0x2064e7 (Form.store64 0x48 1 (.base 5 (.d8 0xc0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2064eb : Site 0x2064eb (Form.load64 0x48 2 (.base 5 (.d8 0xb8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2064ef : Site 0x2064ef (Form.load64 0x48 6 (.base 5 (.d8 0xb0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2064f3 : Site 0x2064f3 (PrepPci.testAl 3) :=
  ⟨PrepPci.testAl_ok _,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2064f5 : Site 0x2064f5 (Form.jcc 5 0x13) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2064f7 : Site 0x2064f7 (Form.inc64 0x48 0xc6) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2064fa : Site 0x2064fa (Form.load32 0 (.base 2 (.d8 0x10))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2064fd : Site 0x2064fd (Form.cmp64 0x48 0xc6) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206500 : Site 0x206500 (Form.jcc32 2 0xfffffdda) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206506 : Site 0x206506 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206508 : Site 0x206508 (Form.jmp8 4) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20650a : Site 0x20650a (Form.load64 0x48 0 (.base 5 (.d8 0xc0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20650e : Site 0x20650e (Form.add8 0x48 0xc4 0x48) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.ProcRecovery.Load
