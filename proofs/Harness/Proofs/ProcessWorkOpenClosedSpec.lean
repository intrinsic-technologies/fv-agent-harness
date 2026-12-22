import Harness.Proofs.ProcessWorkOpenSpec

set_option autoImplicit false

namespace Harness.Proofs.ProcessWorkspace
open Kernel.Spec.Platform JobChannel.HTTPS.Agent Harness.Spec.Runtime
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView

def OpenClosed (r : KernelRun) (k n : Nat) : Prop :=
  ∀ h l j, k ≤ h → l ≤ j → j < k+n →
    Call large r.state 1 h → nr r.state h = 4 → Next r.state 1 h l →
    (r.state l).cpu.GPR[0].toInt ≥ 0 → Call large r.state 1 j → nr r.state j ∈ [4,27] →
    ∃ m, l ≤ m ∧ m < j ∧ Call large r.state 1 m ∧ nr r.state m = 5 ∧
      (r.state m).cpu.GPR[7].toNat = 2

def ScratchPair (r : KernelRun) (j : Nat) : Prop :=
  let fd := fun (d : Fin 32) => ramReadU16 (r.state j).cpu.external (Transport.fdAddr link 1 d)
  fd 0 ≠ 0 ∧ fd 1 ≠ 0 ∧ fd 2 = 0 ∧ fd 3 = 0

def PipeClosed (r : KernelRun) (k n : Nat) : Prop :=
  ∀ h l j, k ≤ h → l ≤ j → j < k+n →
    Call large r.state 1 h → nr r.state h = 27 → Next r.state 1 h l →
    (r.state l).cpu.GPR[0].toInt ≥ 0 → Call large r.state 1 j → nr r.state j ∈ [4,27] →
    ScratchPair r h → ∀ d ∈ [2,3],
    ∃ m, l ≤ m ∧ m < j ∧ Call large r.state 1 m ∧ nr r.state m = 5 ∧
      (r.state m).cpu.GPR[7].toNat = d

def AllocationVacancy (r : KernelRun) (k n : Nat) : Prop :=
  ∀ j, k ≤ j → j < k+n → Call large r.state 1 j → nr r.state j ∈ [4,27] →
    ScratchPair r j

end Harness.Proofs.ProcessWorkspace
