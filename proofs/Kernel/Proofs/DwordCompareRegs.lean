import Kernel.Proofs.PrepCertExtra
import Kernel.Proofs.PrepMapRegs
import Kernel.Proofs.PrepPciRegs

namespace Kernel.Proofs.Direct.DwordCompare
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem ip20144b : Site 0x20144b (PrepCert.Form.cmp32X 0x41 0xfe 0xff) :=
  ⟨PrepCert.Form.cmp32X_bus _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2018e2 : Site 0x2018e2 (PrepMap.cmpReg32 0xd0) :=
  ⟨PrepMap.cmpReg32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208188 : Site 0x208188 (PrepMap.cmpReg32X 0x41 0xc7) :=
  ⟨PrepMap.cmpReg32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208196 : Site 0x208196 (PrepMap.cmpImm32X 0x41 0xfc 0x180001) :=
  ⟨PrepMap.cmpImm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208fa0 : Site 0x208fa0 (PrepPci.cmpEax 0x100) :=
  ⟨PrepPci.cmpEax_ok _,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2090ac : Site 0x2090ac (PrepPci.cmpEax 0x100) :=
  ⟨PrepPci.cmpEax_ok _,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.DwordCompare
