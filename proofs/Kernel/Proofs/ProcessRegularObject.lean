import Kernel.Proofs.ProcessFileRegular
import Kernel.Proofs.AssemblyPark

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine Kernel.Proofs.KernelObjects.Ramfs
open RunGuardCold (ParkHandler)
set_option autoImplicit false

def RegularObjectAtPark : Prop :=
  ∀ {w e sig b u ret idle first n flag k x j a},
    ParkHandler w e sig b u ret idle first n flag k x j a →
    ∀ o : Fin 128, ofKind a.cpu.external o.val = 1 → 4 ≤ (ofObj a.cpu.external o.val).toNat

structure RegularObjects : Prop where
  user : ∀ {w e sig b}, RegularObjectAtUser w e sig b
  entry : RegularObjectAtEntry
  park : RegularObjectAtPark

end Kernel.Proofs.Direct.ProcessFiles
