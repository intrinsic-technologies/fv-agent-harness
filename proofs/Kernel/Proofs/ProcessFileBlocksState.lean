import Kernel.Proofs.ProcessFilesWriteLeafBlocks
import Kernel.Proofs.ProcessFileRegularState
import Kernel.Proofs.ProcessFilesRelease

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine Kernel.Proofs.KernelObjects.Ramfs
open Direct.FsRecovery.Inode (Stack saved Effects)
set_option autoImplicit false

def Bound (m : Ram) : Prop :=
  ∀ a l, a < 256 → l < 2048 → (inoBlk m a l).toNat ≤ 64 * FsRun.poolWords

structure CheckedBlocks (m : Ram) : Prop extends Blocks m where
  bound : Bound m

def NonWriteRows : Prop :=
  Regular.CallRow CheckedBlocks (fun nr => nr ≠ 1 ∧ nr ≠ 3)

def FaultRow : Prop := Regular.TrapRow CheckedBlocks

def ReleaseSplit : Prop :=
  ∀ {words i : Nat} {m n : Ram} {s bp : Addr},
    Effects words i m s bp n → i < 256 → Stack s →
    n = SlotModel.FsRecovery.Inode.output m s bp i →
    (inoSize n i = 0 ∨ n = saved m s bp) ∧
      ∀ a, a ≠ i → a < 256 → Fields m n a

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
