import Kernel.Proofs.ProcessFilesWriteLeafBlocks

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false

def Live (m : Ram) : Prop :=
  ∀ a k, a < 256 → k < 2048 → inoBlk m a k ≠ 0 →
    4096 * k < (inoSize m a).toNat

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
