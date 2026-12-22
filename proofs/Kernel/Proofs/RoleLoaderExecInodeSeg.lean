import Kernel.Proofs.ProcRecoveryLoadOne
import Kernel.Proofs.RoleLoaderExecInodeLoop

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader Kernel.Proofs.KernelObjects.Ramfs UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {s src info : Addr} {n j nr : Nat}
  {x y z : View} {x0 : View} {w : InitialWorld} {D : Addr → Prop} {m a b : Ram}

def afterMapCostI (x0 : View) (n : Nat) (m : Ram) (j : Nat) :=
  3 + (segmentCopyCostI x0 n m j + 12)

def segmentCostI (i : Fin 16) (x0 : View) (n : Nat) (m : Ram) (j : Nat) (a : Ram) :=
  15 + (charge i (pageCount m j) (firstPage m j) a + afterMapCostI x0 n m j)

def oneCostI (i : Fin 16) (x0 : View) (n : Nat) (m : Ram) (j : Nat) (a : Ram) :=
  4 + ((if phType m (phAt j) = 1 then segmentCostI i x0 n m j a else 0) + 6)

end Kernel.Proofs.Direct.ProcRecovery.Load
