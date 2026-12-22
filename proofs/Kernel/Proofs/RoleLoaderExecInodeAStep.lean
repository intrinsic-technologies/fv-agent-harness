import Kernel.Proofs.RoleLoaderExecInodeRoundCost

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {src info done start d count : Addr} {n : Nat}
  {x y z : View} {w : InitialWorld} {D : Addr → Prop}

def truncatedRoundReadCost (y : View) (n : Nat) (start count : Addr) : Nat :=
  4 + (SlotModel.FsRun.Read.cost (refView y start count) n + 27)

end Kernel.Proofs.Direct.ProcRecovery.Load
