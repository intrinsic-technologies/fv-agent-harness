import Kernel.Proofs.PrepCertEntrySites
import Kernel.Proofs.PrepCopyHigh
import Kernel.Proofs.PrepMemoryForms

namespace Kernel.Proofs.Direct.PrepCert.ScanSetup
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot PrepMemory PrepMap
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip20a984 : Site 0x20a984 (Form.load32 0 (.base 5 (.d32 0xffffff58))) := by
  prep_site (Form.load32_ok 0 (.base 5 (.d32 0xffffff58)) (by unfold AddrMode.Valid; decide) rfl rfl)
    with (Form.load32_local 0 (.base 5 (.d32 0xffffff58)))

theorem ip20a98a : Site 0x20a98a (PrepMap.add32X 0x44 0xf0) := by
  prep_reg_site (PrepMap.add32X_prep 0x44 0xf0 (by unfold RexNoWPrefix; decide) rfl)

theorem ip20a98d : Site 0x20a98d (Direct.Form.inc32 0xc0) := by
  prep_reg_site (Form.inc32_ok 0xc0 rfl rfl)

theorem ip20a98f : Site 0x20a98f (Form.store32 0 (.base 5 (.d32 0xffffff5c))) := by
  prep_site (Form.store32_ok 0 (.base 5 (.d32 0xffffff5c)) (by unfold AddrMode.Valid; decide) rfl rfl)
    with (Form.store32_local 0 (.base 5 (.d32 0xffffff5c)))

theorem ip20a995 : Site 0x20a995 (Form.load32X 0x41 1 (.base 15 (.d8 0x18))) := by
  prep_site (Form.load32X_ok 0x41 1 (.base 15 (.d8 0x18)) (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl)
    with (Form.load32X_local 0x41 1 (.base 15 (.d8 0x18)))

theorem ip20a999 : Site 0x20a999 (Direct.Form.jmp8 5) := by
  prep_reg_site (Form.jmp8_ok 5)

theorem ip20a9a0 : Site 0x20a9a0 (Form.storeImm 0x48 (.base 5 (.d8 0x98)) 0) := by
  prep_site (Form.storeImm_ok 0x48 (.base 5 (.d8 0x98)) 0 (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl)
    with (Form.storeImm_local 0x48 (.base 5 (.d8 0x98)) 0)

theorem ip20a9a8 : Site 0x20a9a8 (Form.storeImm 0x48 (.base 5 (.d8 0x90)) 0) := by
  prep_site (Form.storeImm_ok 0x48 (.base 5 (.d8 0x90)) 0 (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl)
    with (Form.storeImm_local 0x48 (.base 5 (.d8 0x90)) 0)

theorem ip20a9b0 : Site 0x20a9b0 (Direct.Form.move 0x4c 0xe0) := by
  prep_reg_site (Form.move_ok 0x4c 0xe0 (by unfold RexWPrefix; decide) rfl)

theorem ip20a9b3 : Site 0x20a9b3 (Form.store64 0x4c 4 (.base 5 (.d8 0xc0))) := by
  prep_site (Form.store64_ok 0x4c 4 (.base 5 (.d8 0xc0)) (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl)
    with (Form.store64_local 0x4c 4 (.base 5 (.d8 0xc0)))

theorem ip20a9b7 : Site 0x20a9b7 (PrepMap.test32X 0x45 0xe4) := by
  prep_reg_site (PrepMap.test32X_prep 0x45 0xe4 (by unfold RexNoWPrefix; decide) rfl)

theorem ip20a9ba : Site 0x20a9ba (Form.jccNear 4 0x12a) := by
  prep_reg_site (Form.jccNear_ok 4 0x12a)

theorem ip20a9c0 : Site 0x20a9c0 (Form.load64 0x48 0 (.base 5 (.d8 0xc0))) := by
  prep_site (Form.load64_ok 0x48 0 (.base 5 (.d8 0xc0)) (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl)
    with (Form.load64_local 0x48 0 (.base 5 (.d8 0xc0)))

theorem ip20a9c4 : Site 0x20a9c4 (Direct.Form.lea 0x48 2 (.abs (some 0) 3 0)) := by
  prep_reg_site (Form.lea_ok 0x48 2 (.abs (some 0) 3 0) (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl)

theorem ip20a9cc : Site 0x20a9cc (Form.xor32X 0x45 0xe4) := by
  prep_reg_site (Form.xor32X_ok 0x45 0xe4 (by unfold RexNoWPrefix; decide) rfl)

theorem ip20a9cf : Site 0x20a9cf (Direct.Form.imm32 0xbe 0x1000) := by
  prep_reg_site (Form.imm32_ok 0xbe 0x1000 (by decide))

theorem ip20a9d4 : Site 0x20a9d4 (Form.xor32X 0x45 0xff) := by
  prep_reg_site (Form.xor32X_ok 0x45 0xff (by unfold RexNoWPrefix; decide) rfl)

theorem ip20a9d7 : Site 0x20a9d7 (Form.store64 0x48 1 (.base 5 (.d8 0xc8))) := by
  prep_site (Form.store64_ok 0x48 1 (.base 5 (.d8 0xc8)) (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl)
    with (Form.store64_local 0x48 1 (.base 5 (.d8 0xc8)))

theorem ip20a9db : Site 0x20a9db (Form.store64 0x48 2 (.base 5 (.d8 0xd0))) := by
  prep_site (Form.store64_ok 0x48 2 (.base 5 (.d8 0xd0)) (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl)
    with (Form.store64_local 0x48 2 (.base 5 (.d8 0xd0)))

theorem ip20a9df : Site 0x20a9df (Direct.Form.jmp8 0x10) := by
  prep_reg_site (Form.jmp8_ok 0x10)

end Kernel.Proofs.Direct.PrepCert.ScanSetup
