import Kernel.Proofs.PipeRetryReach

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessPipeCall
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192

def SleepingTransfer : Prop :=
  ∀ {w e sig b u ret idle first n flag d x l a k t L p wr xs q side},
    ParkHandler w e sig b u ret idle first n flag d x l a →
    Sleepers w e sig b d x →
    let i := roundSlot first n
    let s := traceWith e sig b
    ParkPrefix first n x.cpu.external → FirstUser s k → CoveredPrefix e sig b L →
    l ≤ t → t < L → (procWord i x.cpu.external 14).toNat = scalar side →
    selected a.cpu.external i a.cpu.GPR[6] q side → Transport.bootPipe link s l q.val →
    Commit s k t p wr xs →
    (∃ j, j < d ∧ ScalarIssue s k i j p wr ∧ Away s i j l ∧ AttemptEntry s i j l p ∧
      Issuer pin s k t p wr xs i j ∧
      (∀ r, l ≤ r → r < t → ∀ ys, ¬ Commit s k r p wr ys) ∧
      (Next s i j L → PipeResult (who s k) pin s k i j L p wr)) ∨
    ∃ m r y, 0 < m ∧ l < r ∧ r ≤ t ∧
      ParkReturn w e sig b u ret idle flag (procWord i x.cpu.external 14) l a m r y ∧
      AttemptFrame i a y ∧
      (∀ {k' p' wr' v ys}, FirstUser s k' → l ≤ v → v < r → Commit s k' v p' wr' ys →
        owner p' wr' = i ∧ y.cpu.GPR[0] ≠ kBlock)

end Kernel.Proofs.Direct.PipeRetry
