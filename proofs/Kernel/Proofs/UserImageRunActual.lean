import Kernel.Proofs.ResumeRoundTrip
import Kernel.Proofs.UserStateRegion

namespace Kernel.Proofs.Direct.UserImage
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.PageTable Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s d t : Fin 16} {m r n : Ram} {w : InitialWorld} {x y z : View}
variable {D : Addr → Prop}

theorem protected_frame (hw : valid w) (fr : Frame (Resume.StableByte w) m n) :
    Frame UserState.Protected m n :=
  fr.mono fun _ hp =>
    ⟨fun save => hp.off_write 0 (.inr (.inr save)),
     fun dma => hp.off_nic hw (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid dma)⟩

theorem reads_frame (hw : valid w) (fr : Frame (Resume.StableByte w) m n) (t : Fin 16) :
    Frame (UserState.Reads t) m n := by
  apply fr.mono
  intro p hp
  refine ⟨?_,fun dma => hp.off_nic hw
    (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid dma)⟩
  have bound := hp.bounds
  change ¬ (0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000)
  omega

end Kernel.Proofs.Direct.UserImage
