import Kernel.Proofs.BorrowFormsValidate
import Kernel.Proofs.PrepParamsBranches
import Kernel.Proofs.IngressRunLogic
import Kernel.Proofs.FsRecoveryInodeForms
import Kernel.Proofs.NicExecForms
import Kernel.Proofs.UserAllocRunMasks
import Kernel.Proofs.PrepCertExtra

namespace Kernel.Proofs.Direct.Borrow
open X86 X86.Helpers X86.Machine X86Proofs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip208bea : Site 0x208bea (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl,
    Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip208bec : Site 0x208bec (Form.imm32 0xb9 0x200) :=
  ⟨Form.imm32_ok _ _ (by decide),
    Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208bf4 : Site 0x208bf4 (Form.subImm32 0x48 0xef 0x1000) :=
  ⟨Form.subImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208c08 : Site 0x208c08 (Form.lea 0x48 6 (.rip 0x421db7)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208c0f : Site 0x208c0f (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl,
    Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip208c24 : Site 0x208c24 (Form.imm32 0xbf 0x800000) :=
  ⟨Form.imm32_ok _ _ (by decide),
    Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208c29 : Site 0x208c29 (Form.imm32 0xb9 0x800) :=
  ⟨Form.imm32_ok _ _ (by decide),
    Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208c2e : Site 0x208c2e (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl,
    Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip208c33 : Site 0x208c33 (Form.xor32 0xff) :=
  ⟨Form.xor32_ok _ rfl,
    Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip208c35 : Site 0x208c35 (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl,
    Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip208c37 : Site 0x208c37 (Form.xor32 0xd2) :=
  ⟨Form.xor32_ok _ rfl,
    Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip208c39 : Site 0x208c39 (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl,
    Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip208c3b : Site 0x208c3b (PrepCert.Form.xor32X 0x45 0xc0) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208c3e : Site 0x208c3e (PrepCert.Form.xor32X 0x45 0xc9) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208c41 : Site 0x208c41 (PrepCert.Form.xor32X 0x45 0xd2) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208c44 : Site 0x208c44 (PrepCert.Form.xor32X 0x45 0xdb) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208c47 : Site 0x208c47 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl,
    Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.Borrow
