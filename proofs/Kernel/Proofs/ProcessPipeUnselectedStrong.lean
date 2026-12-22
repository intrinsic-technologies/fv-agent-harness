import Kernel.Proofs.ProcessPipeFreshPeers

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold (AnswerReady)
open ProcessSwitch (Waiting)
open Assembly.Slice (UserResources)
set_option autoImplicit false

def StrongUnselectedFresh : Prop :=
  ∀ {w e sig b k j i n ip dir l},
    PhysicalEntry LiveQueueVisits w e sig b j i → IssuedCall w e sig b j i n ip →
    let s := traceWith e sig b
    FirstUser s k → CoveredPrefix e sig b l → j < l → nr s j = scalar dir →
    (∀ q, ¬ Endpoint s i j q dir) →
    (∃ m a, j < m ∧ m ≤ l ∧
      (∀ t, j ≤ t → t < m → ∀ p wr xs, ¬ Commit s k t p wr xs) ∧
      FreshPeers s i j a ∧
      (FreshPark w e sig b j i ip m a ∨
        ∃ value r, AnswerReady w e sig b (UserResources w) i value m a ∧
          Waiting w e sig b j i ip value 1 r a)) ∨
    ((s l).cpu.CPL ≠ 3 ∧ ∀ t, j ≤ t → t < l → ∀ p wr xs, ¬ Commit s k t p wr xs)

end Kernel.Proofs.Direct.ProcessPipeCall
