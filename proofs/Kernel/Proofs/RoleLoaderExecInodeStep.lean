import Kernel.Proofs.FsRunReadLoop
import Kernel.Proofs.ProcRecoveryLoadCopyStart
import Kernel.Proofs.ProcRecoveryLoadMapCall

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def offInode (i : Fin 16) (s p : Addr) := ¬ Window (s.toNat-192) 80 p ∧ ¬ data i p

structure ITransfer (i : Fin 16) (s : Addr) (m t : Ram) : Prop where
  frame : Frame (offInode i s) m t
  back : UserRun.SlotBacked t i

structure IProgress (i : Fin 16) (s done : Addr) (y z : View) : Prop
    extends CopyHead i s done z where
  change : ITransfer i s y.ram z.ram

def readView (z : View) (s count : Addr) : View :=
  {z with regs := z.put 1 count, ram := pushed s 0x20644b z.ram}

def inodeCost (z : View) (n : Nat) (s count : Addr) : Nat :=
  4 + (SlotModel.FsRun.Read.cost (readView z s count) n + 6)

variable {i : Fin 16} {src info done start d count : Addr} {n : Nat}
  {x y z : View} {w : InitialWorld} {D : Addr → Prop}

end Kernel.Proofs.Direct.ProcRecovery.Load
