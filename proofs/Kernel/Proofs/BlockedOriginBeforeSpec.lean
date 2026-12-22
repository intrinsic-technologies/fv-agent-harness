import Kernel.Proofs.BlockedOriginBound

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open NetRun.DenialVisit (OrdinaryCall)
open SlotModel.SysTransition (PidStep)
set_option autoImplicit false
set_option maxRecDepth 8192

def KeepsCount (s : TraceStates) (r : Nat) : Prop :=
  ∀ k n, k + n = r → (s k).cpu.CPL = 3 → ∀ p, Rings.live s k p (n+1) →
    Rings.count s (r+1) p = Rings.count s r p

def NoTransfer (s : TraceStates) (k l : Nat) : Prop :=
  ∀ r, k ≤ r → r < l → ∀ a p wr xs, FirstUser s a → ¬ Commit s a r p wr xs

def BeforeBound : Prop :=
  ∀ {w e sig b d k x n} {P : Check} {R : Resume.Post},
    Bound e sig b d → Booted pin w e b → Resume.PlanCost e sig P n k x R →
    (∀ r, k ≤ r → P r (traceWith e sig b r) (traceWith e sig b (r+1)) (obsWith e sig b r) →
      (traceWith e sig b r).cpu.CPL = 0 ∧ KeepsCount (traceWith e sig b) r) →
    traceWith e sig b k = x → CoveredPrefix e sig b k → k ≤ d →
    ∃ l y, k + n ≤ l ∧ l ≤ d ∧ Span e sig P k x l y ∧ traceWith e sig b l = y ∧
      NoTransfer (Execution.traceWith e sig b) k l ∧ R l y

def OrdinaryKeeps : Prop :=
  ∀ {w e sig b r o}, valid w →
    OrdinaryCall w e sig r (traceWith e sig b r) (traceWith e sig b (r+1)) o →
    (traceWith e sig b r).cpu.CPL = 0 ∧ KeepsCount (traceWith e sig b) r

end Kernel.Proofs.Direct.PipeRetry
