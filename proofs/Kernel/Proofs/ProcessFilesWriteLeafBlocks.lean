import Kernel.Proofs.KernelObjects.Ramfs.Invariants
import Kernel.Proofs.World
import Kernel.Spec.Guarantees.ProcessView.Files

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false

structure Owned (m : Ram) : Prop where
  used : ∀ a k, a < 256 → k < 2048 → inoBlk m a k ≠ 0 →
    BlkUsed m ((inoBlk m a k).toNat - 1)
  unique : ∀ a k b l, a < 256 → k < 2048 → b < 256 → l < 2048 →
    inoBlk m a k ≠ 0 → inoBlk m a k = inoBlk m b l → a = b ∧ k = l

structure Blocks (m : Ram) : Prop extends Owned m where
  live : ∀ a k, a < 256 → k < 2048 → inoBlk m a k ≠ 0 →
    4096 * k < (inoSize m a).toNat

def BlockAtCall (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Prop :=
  let s := traceWith e sig b
  ∀ {i j}, Booted pin w e b → CoveredPrefix e sig b (j+1) →
    ProcessView.Call pin s i j → Blocks (s j).cpu.external

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
