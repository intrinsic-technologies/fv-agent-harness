import Harness.Proofs.ProcessWorkOpenCalls

noncomputable section

set_option autoImplicit false

namespace Harness.Proofs.ProcessWorkspace
open JobChannel.HTTPS.Agent Harness.Spec.Runtime
open Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView

def fdCell (r : KernelRun) (j : Nat) (d : Fin 32) :=
  ramReadU16 (r.state j).cpu.external (Transport.fdAddr link 1 d)

structure ScratchSteps (r : KernelRun) (k n : Nat) : Prop where
  start : ∀ l, k ≤ l → l ≤ k+n → FirstVisit r.state 1 l →
    ∀ d : Fin 32, d.val ∈ [2,3] → fdCell r l d = 0
  keep : ∀ h l, k ≤ h → l ≤ k+n → Next r.state 1 h l →
    (Call large r.state 1 h → nr r.state h ∉ [4,5,23,27,28,29]) →
    ∀ d, fdCell r l d = fdCell r h d
  close : ∀ h l, k ≤ h → l ≤ k+n → Next r.state 1 h l →
    Call large r.state 1 h → nr r.state h = 5 →
    ∀ d, fdCell r l d = if d.val = (r.state h).cpu.GPR[7].toNat then 0 else fdCell r h d
  opened : ∀ h l, k ≤ h → l ≤ k+n → Next r.state 1 h l →
    Call large r.state 1 h → nr r.state h = 4 → ScratchPair r h →
    ∀ d : Fin 32, d.val ∈ [2,3] →
      (0 ≤ (r.state l).cpu.GPR[0].toInt → d.val ≠ 2) → fdCell r l d = 0
  failedPipe : ∀ h l, k ≤ h → l ≤ k+n → Next r.state 1 h l →
    Call large r.state 1 h → nr r.state h = 27 → (r.state h).cpu.GPR[6].toNat = 0 →
    ScratchPair r h → (r.state l).cpu.GPR[0].toInt < 0 → ScratchPair r l

variable {r : KernelRun} {h : Nat} {d : Fin 32}

theorem ScratchPair.empty (free : ScratchPair r h) (which : d.val ∈ [2,3]) :
    fdCell r h d = 0 := by
  rcases List.mem_cons.mp which with eq | last
  · have e : d = 2 := Fin.ext eq
    subst d
    exact free.2.2.1
  · have e : d = 3 := Fin.ext (List.mem_singleton.mp last)
    subst d
    exact free.2.2.2

end Harness.Proofs.ProcessWorkspace
