import Kernel.Proofs.PipeRetrySleeping
import Kernel.Proofs.PipeRetryPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessPipeCall ProcessSwitch
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false
set_option maxRecDepth 8192

def SleepingVector : Prop :=
  ∀ {w e sig b k u ret idle first n flag d x t a wr},
    ParkHandler w e sig b u ret idle first n flag d x t a →
    Sleepers w e sig b d x →
    let i := roundSlot first n
    let s := traceWith e sig b
    FirstUser s k → (procWord i x.cpu.external 14).toNat = scalar wr + 2 →
    ∃ j, k ≤ j ∧ j < d ∧ Call pin s i j ∧ nr s j = scalar wr + 2 ∧
      Away s i j t ∧ Arguments s j (view a) ∧ pid s t i = pid s j i ∧
      ∀ p, selected a.cpu.external i a.cpu.GPR[6] p wr → Transport.bootPipe link s t p.val →
        Endpoint s i j p wr

def SleepingPlan : Prop :=
  ∀ {w e sig b k l u ret idle first n flag d x t a p wr},
    ParkHandler w e sig b u ret idle first n flag d x t a →
    Sleepers w e sig b d x →
    let i := roundSlot first n
    let s := traceWith e sig b
    FirstUser s k → CoveredPrefix e sig b l → t ≤ l →
    (procWord i x.cpu.external 14).toNat = scalar wr →
    selected a.cpu.external i a.cpu.GPR[6] p wr → Transport.bootPipe link s t p.val →
    ∃ j P m, j < d ∧ ScalarIssue s k i j p wr ∧ Away s i j t ∧ AttemptEntry s i j t p ∧
      0 < m ∧ Resume.PlanCost e sig P m t a
        (RetryPost w e sig b u ret idle flag (procWord i x.cpu.external 14) k l j t i p wr a m) ∧
      (∀ v z c o, P v z c o → ParkTick w e sig b v z c o) ∧
      (∀ r y, t ≤ r → r ≤ l → Span e sig P t a r y →
        AttemptPrefix s k i j t r p wr ∧
        ∀ v, t ≤ v → v < r → ∀ q side xs, Commit s k v q side xs → q = p)

end Kernel.Proofs.Direct.PipeRetry
