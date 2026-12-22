import Kernel.Proofs.ProcessFilesWriteLeafBlocks
import Kernel.Proofs.ProcessFilesWriteLeafMap

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.RamfsWrite SlotModel.ColdGuardWrite
set_option autoImplicit false

def PickBounds : Prop :=
  ∀ {m r : Ram} {i k n : Nat} {off : Addr},
    RamfsInv FsRun.poolWords m → i < 256 → blockIndex off k < 2048 →
      GetBlock i off k m r n → RamfsInv FsRun.poolWords r

def PickOther : Prop :=
  ∀ {m r : Ram} {i k n : Nat} {off : Addr} {a l : Nat},
    RamfsInv FsRun.poolWords m → i < 256 → blockIndex off k < 2048 →
      GetBlock i off k m r n → a < 256 → l < 2048 → ¬ (a = i ∧ l = blockIndex off k) →
      inoBlk r a l = inoBlk m a l

def PickSize : Prop :=
  ∀ {m r : Ram} {i k n : Nat} {off : Addr} {a : Nat},
    RamfsInv FsRun.poolWords m → i < 256 → blockIndex off k < 2048 →
      GetBlock i off k m r n → a < 256 → inoSize r a = inoSize m a

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
