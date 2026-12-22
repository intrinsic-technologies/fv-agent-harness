import Kernel.Proofs.ProcessSwitchVisit
import Kernel.Spec.Guarantees.ProcessView.Calls

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView
set_option autoImplicit false

structure Visit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k j t : Nat) (v : Slot) : Prop where
  order : k ≤ j ∧ j < t
  user : User (traceWith e sig b) j v
  inside : ∀ r, j < r → r ≤ t → (traceWith e sig b r).cpu.CPL ≠ 3
  entry : ProcessSwitch.KernelVisit w e sig b j v

def CommitVisits : Prop :=
  ∀ {w e sig b k t p wr xs}, Booted pin w e b →
    FirstUser (traceWith e sig b) k → CoveredPrefix e sig b (t+1) →
    Commit (traceWith e sig b) k t p wr xs →
    ∃ j v, Visit w e sig b k j t v

end Kernel.Proofs.Direct.ProcessPipeVisit
