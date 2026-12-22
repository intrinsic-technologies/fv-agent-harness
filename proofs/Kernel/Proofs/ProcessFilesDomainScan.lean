import Kernel.Proofs.ProcessFilesDomainFrame
import Kernel.Proofs.ProcessFileRegularSchedule
import Kernel.Proofs.ProcessFilesReadRow

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false

theorem Domain.scanFrame : Regular.ScanFrame Domain := by
  intro m n fr old
  have table : Frame (Window 0x222ae0 0x206800) m n := by
    refine fr.mono fun p hp => ?_
    unfold Window at hp
    omega
  have counter : Inside (fun p => 0x20d1f0 ≤ p.toNat ∧ p.toNat < 0x62a9f0) 0x4292e0 8 := by
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    omega
  exact old.keep (Fields.table table (i := 0) (by decide) 24 32 (by decide))
    (fr.load counter) (fun v _ => Fields.table table v.isLt)

theorem Regular.readDomain [Kernel.Proofs.NetworkConfig] : Regular.AtResult Domain ReadAt :=
  Regular.readMetadata (fun fr d => d.frame fr)

end Kernel.Proofs.Direct.ProcessFiles
