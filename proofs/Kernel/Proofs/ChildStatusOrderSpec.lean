import Kernel.Proofs.World
import Kernel.Spec.Guarantees.ProcessView.Steps
import Kernel.Spec.Guarantees.ProcessView.Files

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildStatus
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open ProcessView (Call User Next nr pid)
set_option autoImplicit false

def WaitOrder : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {i t h j l : Nat} {q : Fin 16},
    Booted pin w e b → CoveredPrefix e sig b h →
    let s := traceWith e sig b
    Call pin s 1 i → nr s i = 22 → ProcessView.Files.Applied s i t →
    0 < (s t).cpu.GPR[0].toInt → t < h → 3 ≤ q.val → User s h q →
    (pid s h q).toNat = (s t).cpu.GPR[0].toNat →
    t ≤ j → Call pin s 1 j → nr s j = 24 → (s j).cpu.GPR[2] = 0 →
    (s j).cpu.GPR[7].toNat = (s t).cpu.GPR[0].toNat → Next s 1 j l → l ≤ h → False

end Kernel.Proofs.Direct.ChildStatus
