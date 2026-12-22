import Kernel.Proofs.ProcessFileBytesRows
import Kernel.Proofs.ProcessFileBytesRegion
import Kernel.Proofs.PrepMapSeekChoice

namespace Kernel.Proofs.Direct.ProcessFileBytes
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false

def Along (s : TraceStates) (j m : Nat) : Prop :=
  ∀ u : Files.Inode, u = 0 ∨ Files.generation (s m).cpu.external u ≠ 0 ∨
    0 < Files.size (s m).cpu.external u →
    ∀ k, j ≤ k → k < m →
      Frame (fun p => (Window (inodeAddr u.val).toNat 32 p ∨
        Window ((inodeAddr u.val).toNat + 40) 8256 p) ∨ c6iMetalLayout.ramfsPool.contains p)
        (s k).cpu.external (s (k+1)).cpu.external

def ReleaseLaw : Prop :=
  ∀ {s : TraceStates} {l j : Nat}, l ≤ j → Along s l j →
    RamfsInv FsRun.poolWords (s j).cpu.external → Preserves s l j

def PositionLaw : Prop :=
  ∀ {s : TraceStates} {k : Nat},
    Frame (fun p => SlotModel.SysSeek.ReadByte p ∨ c6iMetalLayout.ramfsPool.contains p)
      (s k).cpu.external (s (k+1)).cpu.external → Preserves s k (k+1)

end Kernel.Proofs.Direct.ProcessFileBytes
