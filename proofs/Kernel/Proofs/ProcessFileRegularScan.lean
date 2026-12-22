import Kernel.Proofs.ProcessFileRegularSchedule
import Kernel.Proofs.ProcessFileRegularFrame

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.SymbolRegions Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.DwordCompare.Write (position)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n : Ram}

theorem scanAgreement (fr : Frame (fun p => 0x20d1f0 ≤ p.toNat ∧ p.toNat < 0x62a9f0) m n) :
    AgreeOn ramfsInvSupport m n := by
  have bounds : ∀ r ∈ ramfsInvSupport, 0x222ae0 ≤ r.start ∧ r.start + r.size ≤ 0x629300 :=
    by decide +kernel
  intro r hr j hj
  have := bounds r hr
  symm
  apply fr
  rw [addr_nat (by omega)]
  omega

end Kernel.Proofs.Direct.ProcessFiles.Regular
