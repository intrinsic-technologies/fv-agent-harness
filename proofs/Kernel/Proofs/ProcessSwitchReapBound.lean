import Kernel.Proofs.ProcessSwitchBefore
import Kernel.Proofs.ProcessRingsReleaseTick
import Kernel.Proofs.ProcessRingsUsed
import Kernel.Proofs.RunGuardPhysicalGuard
import Kernel.Proofs.RunGuardPhysicalExitCarry

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold NetRun.DenialVisit
open SlotModel.SysTransition (quiet_of_row quiet_of_rows used_of_live)
open SlotModel.FsRecovery.Close (UsedAt)
open PipeRetry (KeepsCount)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b g : PlatformState} {i : Fin 16} {t : Nat}

theorem keepsLiveRows (priv : (traceWith e sig b t).cpu.CPL = 0)
    (rows : ∀ p, UsedAt (traceWith e sig b t).cpu.external p →
      Frame (BootRow p) (traceWith e sig b t).cpu.external (traceWith e sig b (t+1)).cpu.external) :
    KeepsCount (traceWith e sig b) t := by
  intro j n eq user p live
  have lt : j < t := by
    apply Nat.lt_of_not_ge
    intro bad
    rw [show j = t by omega,priv] at user
    exact absurd user (by decide)
  have used := used_of_live live lt (by omega)
  exact (quiet_of_row (s := traceWith e sig b) (t := t) (p := p) (rows p used)).cnt

theorem keepsRows (rows : Frame BootRows (traceWith e sig b t).cpu.external
    (traceWith e sig b (t+1)).cpu.external) : KeepsCount (traceWith e sig b) t := by
  intro _ _ _ _ p _
  exact (quiet_of_rows (s := traceWith e sig b) (t := t) (p := p) rows).cnt

variable [Kernel.Proofs.NetworkConfig]

theorem exitKeep (hw : valid w)
    (edge : Edge e sig t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t))
    (step : ExitReapTick w e sig t (traceWith e sig b t) (traceWith e sig b (t+1))
      (obsWith e sig b t)) :
    (traceWith e sig b t).cpu.CPL = 0 ∧ KeepsCount (traceWith e sig b) t := by
  have priv := (step.checks (b := b) hw edge).2.priv
  refine ⟨priv,?_⟩
  cases step with
  | release h => exact keepsLiveRows priv h.usedRows
  | unmap h => exact keepsRows (cleanupRows hw h).frame
  | orphan h => exact keepsRows (h.detail.rows fun _ hp => .inl (rowFileBytes hp)).frame
  | kernel h => exact keepsRows (h.detail.rows fun _ hp => .inl (rowFileBytes hp)).frame

theorem trapKeep (hw : valid w)
    (edge : Edge e sig t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t))
    (step : TrapReapEvent w e sig g i t (traceWith e sig b t) (traceWith e sig b (t+1))
      (obsWith e sig b t)) :
    (traceWith e sig b t).cpu.CPL = 0 ∧ KeepsCount (traceWith e sig b) t := by
  have priv := (step.checks (b := b) hw edge).2.priv
  refine ⟨priv,?_⟩
  cases step with
  | release h => exact keepsLiveRows priv h.usedRows
  | unmap h => exact keepsRows (cleanupRows hw h).frame
  | orphan h => exact keepsRows (h.detail.rows fun _ hp => .inl (rowFileBytes hp)).frame
  | pop h => exact keepsRows (h.rows fun _ hp => .inl (.inr (rowFileBytes hp))).frame
  | scan h => exact keepsRows (h.rows hw).frame

end Kernel.Proofs.Direct.ProcessSwitch
