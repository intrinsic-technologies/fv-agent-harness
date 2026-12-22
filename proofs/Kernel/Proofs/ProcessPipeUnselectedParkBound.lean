import Kernel.Proofs.ProcessPipeUnselectedPark

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open SlotModel.SysTransition (procWord)
open SlotModel.Schedule (roundSlot)
open RunGuardCold (ParkHandler ParkReturn)
set_option autoImplicit false

def StrongUnselectedRetry : Prop :=
  ∀ {w e sig b u ret idle first n flag d x l a k dir t p wr xs},
    ParkHandler w e sig b u ret idle first n flag d x l a →
    let i := roundSlot first n
    let s := Execution.traceWith e sig b
    FirstUser s k → (procWord i x.cpu.external 14).toNat = scalar dir → l ≤ t →
    Execution.CoveredPrefix e sig b (t+1) → Commit s k t p wr xs →
    (∀ r, l ≤ r → r ≤ t → (Checked.Execution.traceWith e sig b r).cpu.CPL ≠ 3) →
    (∀ q, selected a.cpu.external i a.cpu.GPR[6] q dir → ¬ Transport.bootPipe link s l q.val) →
    ∃ m r y, 0 < m ∧ l < r ∧ r ≤ t ∧
      ParkReturn w e sig b u ret idle flag (procWord i x.cpu.external 14) l a m r y ∧
      AttemptFrame i a y ∧ ∀ v, l ≤ v → v < r → ∀ q w' ys, ¬ Commit s k v q w' ys

end Kernel.Proofs.Direct.ProcessPipeCall
