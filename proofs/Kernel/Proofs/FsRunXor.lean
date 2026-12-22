import Kernel.Proofs.PrepCertExtra
import Kernel.Proofs.DirectExtra

namespace Kernel.Proofs.Direct.FsRun.Create
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem ip202417 : Site 0x202417 (PrepCert.Form.xor32X 0x45 0xc9) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202473 : Site 0x202473 (PrepCert.Form.xor32X 0x45 0xf6) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2024c6 : Site 0x2024c6 (PrepCert.Form.xor32X 0x45 0xf6) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.FsRun.Create
