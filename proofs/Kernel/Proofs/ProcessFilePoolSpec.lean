import Kernel.Proofs.World
import Kernel.Spec.Guarantees.ProcessView.Files

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool

open Kernel.Spec Kernel.Spec.Execution Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
set_option autoImplicit false

def Retained (s : TraceStates) (t j : Nat) : Prop :=
  ∀ m, t ≤ m → m < j → Call pin s 1 m → nr s m ∉ [5,23,25,28,29]

def Holds (s : TraceStates) (t j fd : Nat) (o : Files.Description) (u : Files.Inode) : Prop :=
  ∀ l, t ≤ l → l ≤ j →
    Files.File (s l) 1 fd o u ∧
    Files.generation (s l).cpu.external u = Files.generation (s t).cpu.external u

def OpenAtCuts : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {h t j : Nat}, Booted pin w e b → CoveredPrefix e sig b j →
    let s := traceWith e sig b
    t < j → Call pin s 1 h → (s h).cpu.GPR[0] = 4 →
    Files.Applied s h t → (s t).cpu.GPR[0].toInt ≥ 0 →
    User s j 1 → pid s h 1 = pid s j 1 → Retained s t j →
    ∀ o u, Files.File (s t) 1 (s t).cpu.GPR[0].toNat o u →
      Holds s t j (s t).cpu.GPR[0].toNat o u

end Kernel.Proofs.Direct.ProcessFilePool
