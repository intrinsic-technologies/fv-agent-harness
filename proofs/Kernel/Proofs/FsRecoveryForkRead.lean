import Kernel.Proofs.FsRecoveryFork
import Kernel.Proofs.LoaderSpanRelocate
import Kernel.Proofs.ByteFrame

namespace Kernel.Proofs.Direct.FsRecovery
open X86.Machine X86Proofs
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

local notation "lm" => KernelLinkMap.pinned

variable {m r : Ram} {p c i : Fin 16} {d f : Fin 32}

theorem same_entry (eq : entry r i d = entry m p f) :
    ramReadU16 r (fdAddr lm i d) = ramReadU16 m (fdAddr lm p f) ∧
    ramReadU32 r (fdAddr lm i d) = ramReadU32 m (fdAddr lm p f) := by
  constructor
  · apply UInt16.toNat_inj.mp
    rw [← entry_number, ← entry_number, eq]
  · apply UInt32.toBitVec_inj.mp
    rw [← (descriptor_reads r i d).2, ← (descriptor_reads m p f).2]
    exact eq

end Kernel.Proofs.Direct.FsRecovery
