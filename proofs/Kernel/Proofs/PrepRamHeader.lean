import Kernel.Proofs.PrepPciStack
import Kernel.Proofs.PrepMemoryPlaced
import Kernel.Proofs.PrepRamMultiboot

namespace Kernel.Proofs.Direct.PrepRam
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {m r t u : Ram}

theorem return_frame (pci : PrepPci.Kept 0x123fef0 r t)
    (quiet : Frame (fun p => ¬ PrepNmi.Scratch false p) t u) : Frame PrepMemory.away r u := by
  have off : ∀ p, PrepMemory.away p → ¬ PrepNmi.Scratch false p := by
    intro p hp
    change ¬ (0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000)
    unfold PrepMemory.away at hp
    omega
  refine Frame.trans (pci.frame.mono ?_) (quiet.mono off)
  intro p hp
  refine ⟨off p hp,?_⟩
  change p.toNat < 0x123fea8 ∨ 0x123fef0 ≤ p.toNat
  unfold PrepMemory.away at hp
  omega

theorem Tags.header (tags : Tags l m) (image : Frame (Window 0x200000 0xd210) m r) :
    Tags l r := by
  apply tags.frame
  apply image.mono
  intro p hp
  unfold Window at *
  omega

end Kernel.Proofs.Direct.PrepRam
