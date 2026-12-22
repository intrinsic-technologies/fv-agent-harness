import Kernel.Proofs.BlockedOriginBound

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessSwitch
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192

def OtherCut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (v : Slot) (j d : Nat) : Prop :=
  ∃ l y, j < l ∧ l ≤ d ∧ Approach w e sig b l y ∧
    (∀ i, BlockedIO y i → i ≠ v ∧
      Frame (IssueBytes i) (traceWith e sig b j).cpu.external y.cpu.external ∧
      Frame (UserState.Reads i) (traceWith e sig b j).cpu.external y.cpu.external) ∧
    (∀ r, j < r → r < l → ∀ k p wr xs, FirstUser (Execution.traceWith e sig b) k →
      ¬ Commit (Execution.traceWith e sig b) k r p wr xs)

def OtherCalls (accepts : Nat → Prop) : Prop :=
  ∀ {w e sig b j v n ip d},
    PhysicalEntry LiveQueueVisits w e sig b j v → IssuedCall w e sig b j v n ip →
    accepts (nr (traceWith e sig b) j) → j < d →
    BlockFrame.Interior (traceWith e sig b) j d → Bound e sig b d →
    OtherCut w e sig b v j d

def OtherFault : Prop :=
  ∀ {w e sig b j v d},
    PhysicalEntry LiveQueueVisits w e sig b j v →
    UserRun.AtTrap w sig (j+1) v (traceWith e sig b (j+1)) → j < d →
    BlockFrame.Interior (traceWith e sig b) j d → Bound e sig b d →
    OtherCut w e sig b v j d

end Kernel.Proofs.Direct.PipeRetry
