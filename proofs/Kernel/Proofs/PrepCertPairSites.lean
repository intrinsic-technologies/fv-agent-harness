import Kernel.Proofs.PrepCertEntrySites
import Kernel.Proofs.PrepCopyHigh
import Kernel.Proofs.PrepMemoryCompare
import Kernel.Proofs.PortCodecCmp

namespace Kernel.Proofs.Direct.PrepCert.Pairs
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot PrepMemory PrepMap
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip20aaea : Site 0x20aaea (Form.load64 0x48 0 (.base 5 (.d8 0xc0))) := by
  prep_site (Form.load64_ok 0x48 0 (.base 5 (.d8 0xc0)) (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl)
    with (Form.load64_local 0x48 0 (.base 5 (.d8 0xc0)))

theorem ip20aaee : Site 0x20aaee (Direct.Form.add8 0x48 0xc0 4) := by
  prep_reg_site (Form.add8_ok 0x48 0xc0 4 (by unfold RexWPrefix; decide) rfl rfl)

theorem ip20aaf2 : Site 0x20aaf2 (Direct.Form.move32 0xc1) := by
  prep_reg_site (Form.move32_ok 0xc1 rfl)

theorem ip20aaf4 : Site 0x20aaf4 (Form.immByteX 0x40 0xb6 1) := by
  prep_reg_site (PrepParams.RegStep.prep (Form.immByteX_raw 0x40 0xb6 1 (by unfold RexPrefix; decide) (by decide)))

theorem ip20aaf7 : Site 0x20aaf7 (Direct.Form.xor32 0xd2) := by
  prep_reg_site (Form.xor32_ok 0xd2 rfl)

theorem ip20aaf9 : Site 0x20aaf9 (Direct.Form.jmp8 0xf) := by
  prep_reg_site (Form.jmp8_ok 0xf)

theorem ip20aafb : Site 0x20aafb (Direct.Form.inc64 0x48 0xc2) := by
  prep_reg_site (Form.inc64_ok 0x48 0xc2 (by unfold RexWPrefix; decide) rfl rfl)

theorem ip20aafe : Site 0x20aafe (Direct.Form.cmp64 0x48 0xc2) := by
  prep_reg_site (Form.cmp64_ok 0x48 0xc2 (by unfold RexWPrefix; decide) rfl)

theorem ip20ab01 : Site 0x20ab01 (Form.setByteX 0x40 2 0xc6) := by
  prep_reg_site (PrepParams.RegStep.prep (Form.setByteX_raw 0x40 2 0xc6 (by unfold RexPrefix; decide) rfl))

theorem ip20ab05 : Site 0x20ab05 (Direct.Form.cmp64 0x48 0xca) := by
  prep_reg_site (Form.cmp64_ok 0x48 0xca (by unfold RexWPrefix; decide) rfl)

theorem ip20ab08 : Site 0x20ab08 (Direct.Form.jcc 4 0x42) := by
  prep_reg_site (Form.jcc_ok 4 0x42)

theorem ip20ab0a : Site 0x20ab0a (Direct.Form.test64 0x48 0xd2) := by
  prep_reg_site (Form.test64_ok 0x48 0xd2 (by unfold RexWPrefix; decide) rfl)

theorem ip20ab0d : Site 0x20ab0d (Direct.Form.jcc 4 0xec) := by
  prep_reg_site (Form.jcc_ok 4 0xec)

theorem ip20ab0f : Site 0x20ab0f (Form.load32 7 (.sib 5 (some 2) 3 (.d32 0xffffff40))) := by
  prep_site (Form.load32_ok 7 (.sib 5 (some 2) 3 (.d32 0xffffff40)) (by unfold AddrMode.Valid; decide) rfl rfl)
    with (Form.load32_local 7 (.sib 5 (some 2) 3 (.d32 0xffffff40)))

theorem ip20ab16 : Site 0x20ab16 (Form.load32X 0x44 0 (.sib 5 (some 2) 3 (.d32 0xffffff44))) := by
  prep_site (Form.load32X_ok 0x44 0 (.sib 5 (some 2) 3 (.d32 0xffffff44)) (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl)
    with (Form.load32X_local 0x44 0 (.sib 5 (some 2) 3 (.d32 0xffffff44)))

theorem ip20ab1e : Site 0x20ab1e (Form.xor32X 0x45 0xc9) := by
  prep_reg_site (Form.xor32X_ok 0x45 0xc9 (by unfold RexNoWPrefix; decide) rfl)

theorem ip20ab21 : Site 0x20ab21 (Direct.Form.jmp8 8) := by
  prep_reg_site (Form.jmp8_ok 8)

theorem ip20ab23 : Site 0x20ab23 (Direct.Form.inc64 0x49 0xc1) := by
  prep_reg_site (Form.inc64_ok 0x49 0xc1 (by unfold RexWPrefix; decide) rfl rfl)

theorem ip20ab26 : Site 0x20ab26 (Direct.Form.cmp64 0x4c 0xca) := by
  prep_reg_site (Form.cmp64_ok 0x4c 0xca (by unfold RexWPrefix; decide) rfl)

theorem ip20ab29 : Site 0x20ab29 (Direct.Form.jcc 4 0xd0) := by
  prep_reg_site (Form.jcc_ok 4 0xd0)

theorem ip20ab33 : Site 0x20ab33 (Direct.Form.jcc 3 0xee) := by
  prep_reg_site (Form.jcc_ok 3 0xee)

theorem ip20ab3d : Site 0x20ab3d (Direct.Form.jcc 3 0xe4) := by
  prep_reg_site (Form.jcc_ok 3 0xe4)

end Kernel.Proofs.Direct.PrepCert.Pairs
