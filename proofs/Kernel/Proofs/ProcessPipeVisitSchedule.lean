import Kernel.Proofs.ProcessPipeVisitAnchor
import Kernel.Proofs.ProcessSwitchAdvance
import Kernel.Spec.Guarantees.ProcessView.Calls

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Checked.Execution
open SlotModel.Schedule (roundSlot stateWord)
open SlotModel.SysTransition (procWord)
open RunGuardCold ProcessSwitch
set_option autoImplicit false
set_option maxRecDepth 8192

def Attributed (s : TraceStates) (k t : Nat) (p : Rings.Pipe) (wr : Bool)
    (xs : List UInt8) : Prop :=
  ∃ i j, Issuer pin s k t p wr xs i j ∧
    (nr s j = scalar wr → ∀ r, j < r → r < t → ∀ ys, ¬ Commit s k r p wr ys)

def VisitAttribution : Prop :=
  ∀ {w e sig b k t p wr xs}, Booted pin w e b →
    FirstUser (Execution.traceWith e sig b) k → Execution.CoveredPrefix e sig b (t+1) →
    Commit (Execution.traceWith e sig b) k t p wr xs →
    Attributed (Execution.traceWith e sig b) k t p wr xs

def Inside (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (l t : Nat) : Prop :=
  l ≤ t ∧ ∀ r, l ≤ r → r ≤ t → (traceWith e sig b r).cpu.CPL ≠ 3

end Kernel.Proofs.Direct.ProcessPipeVisit
