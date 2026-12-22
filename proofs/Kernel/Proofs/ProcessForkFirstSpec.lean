import Kernel.Proofs.World
import Kernel.Spec.Guarantees.ProcessView.Images

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open ProcessView (Call nr User Away pid Registers link)
open ProcessView.Files (Applied)
open ProcessView.Images (CopiedWindow)
set_option autoImplicit false

def FirstForkChild : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {p q : Fin 16} {j t l : Nat},
    let s := traceWith e sig b
    Booted pin w e b → CoveredPrefix e sig b l → Call pin s p j → nr s j = 22 →
    Applied s j t → 0 < (s t).cpu.GPR[0].toInt → 3 ≤ q.val →
    Transport.procField link (s t) q link.procStateOff = 1 →
    (pid s t q).toNat = (s t).cpu.GPR[0].toNat →
    t < l → User s l q → Away s q t l → pid s l q = pid s t q →
    Registers s j l ∧ (s l).cpu.GPR[0] = 0 ∧ CopiedWindow (s j) (s l) p q

end Kernel.Proofs.Direct.ProcessFiles
