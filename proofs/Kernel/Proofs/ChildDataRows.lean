import Kernel.Proofs.ChildKeep
import Kernel.Proofs.NicAdminMacTrapXK
import Kernel.Proofs.ChildDataVisit
import Kernel.Proofs.ChildRowStep

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
namespace Kernel.Proofs.Direct.ChildData
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.DwordCompare

def VisitRows (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (j : Nat) (a : PlatformState) (i : Fin 16) (sp ret : Addr) : Check := fun t b c o =>
  Visit (view a) i sp ret t b c o ∧ ChildRow.LocalRowEdge w e sig j a t b c o

def EffectRows : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {j : Nat} {x : PlatformState} {p : Fin 16} {n : Nat} {m : Ram}
    {t : Nat} {a c : PlatformState} {o : StepObs},
    Effect p n m t a c o →
    (PrepCopy.Pipe.count m p).toNat + n ≤ 4096 →
    ChildRow.LocalRowEdge w e sig j x t a c o

end Kernel.Proofs.Direct.ChildData
