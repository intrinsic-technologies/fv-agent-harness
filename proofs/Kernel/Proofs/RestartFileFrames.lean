import Kernel.Proofs.RestartPreserves
import Kernel.Proofs.RestartUser

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit.Restart
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open ProcessSwitch (IssueBytes PeerArrival)
open SlotModel.Schedule (stateWord RoundEntry HeldBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k t : Nat} {i : Fin 16}

def BlockedIssues (x y : PlatformState) : Prop :=
  ∀ v, stateWord y.cpu.external v = 2 →
    Frame (IssueBytes v) x.cpu.external y.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem BlockedIssues.prepend (h : BlockedIssues y z)
    (held : ∀ v, Frame (HeldBytes v) x.cpu.external y.cpu.external) : BlockedIssues x z :=
  fun v blocked => ((held v).mono (Q := IssueBytes v) fun _ hp => IssueBytes.held hp).trans (h v blocked)

theorem userIssues (boot : Booted pin w e b)
    (cov : CoveredPrefix e sig b t)
    (inside : ∀ r, k ≤ r → r < t → (traceWith e sig b r).cpu.CPL ≠ 3)
    (hit : PeerArrival w e sig b i k x t) : BlockedIssues x (traceWith e sig b t) := by
  have same : AllFrames x x := fun _ => ⟨.refl _,.refl _⟩
  have out := arrived boot ((ProcessBoundary.replay boot).covered.mpr cov) inside
    (Nat.le_refl _) same hit
  exact fun v blocked => (out v blocked).1

def RejectedAt (R : TraceStates → Nat → Nat → Prop)
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (x : PlatformState) (t : Nat) : Prop :=
  ∃ d y, k < d ∧ d < t ∧ WaitingScan w e sig b d y none 0x2071d0 ∧
    RoundEntry 0x2071d0 (view y) ∧ BlockedIssues x y ∧ R (traceWith e sig b) k d

end Kernel.Proofs.Direct.ProcessPipeVisit.Restart
