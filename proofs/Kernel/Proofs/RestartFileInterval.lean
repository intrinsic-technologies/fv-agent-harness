import Kernel.Proofs.RestartFileFrames
import Kernel.Proofs.ProcessOutsideRescanSpec

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit.Restart
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
open ProcessOutside.ScheduleProof (RowRelation PositionLaw PositionSpan)
open ProcessOutside.Release (Along)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000

def AlongLaw (R : ProcessOutside.ScheduleProof.Relation) : Prop :=
  ∀ {s : TraceStates} {l j}, l ≤ j → Along s l j →
    RamfsInv FsRun.poolWords (s j).cpu.external → R s l j

variable {R : ProcessOutside.ScheduleProof.Relation} {s : TraceStates} {k d : Nat}

private theorem positionSteps (rules : RowRelation R) (position : PositionLaw R)
    (le : k ≤ d) (path : PositionSpan s k d) :
    R s k d ∧ Frame FsRun.Metadata (s d).cpu.external (s k).cpu.external := by
  suffices ∀ r, k ≤ r → r ≤ d →
      R s k r ∧ Frame FsRun.Metadata (s r).cpu.external (s k).cpu.external from
    this d le (Nat.le_refl _)
  intro r hr
  induction hr with
  | refl => exact fun _ => ⟨rules.refl _ _,.refl _⟩
  | @step j hj ih =>
    intro hi
    obtain ⟨prior,back⟩ := ih (Nat.le_of_succ_le hi)
    have step := path j hj hi
    have reverse : Frame FsRun.Metadata (s (j+1)).cpu.external (s j).cpu.external :=
      fun p hp => (step p (.inl (.inl (.inl hp)))).symm
    exact ⟨rules.trans hj (Nat.le_succ _) prior (position step),reverse.trans back⟩

theorem rescanRelation {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x : PlatformState} {i : Fin 16} {t : Nat}
    (rules : RowRelation R) (position : PositionLaw R) (release : AlongLaw R)
    (rescan : ProcessOutside.ScheduleProof.Rescan w e sig b i k x t) :
    RejectedAt R w e sig b k x t := by
  obtain ⟨q,y,lo,hi,scan,entry,fr,l,j,kl,lj,jq,head,_,along,tail⟩ := rescan
  obtain ⟨left,_⟩ := positionSteps rules position kl head
  obtain ⟨right,back⟩ := positionSteps rules position jq tail
  have final : RamfsInv FsRun.poolWords (traceWith e sig b q).cpu.external := by
    rw [scan.actual]
    exact scan.resources.tables.boot.fs
  have mid := release lj along (final.of_agreeOn (FsRun.metadata_agreement back))
  exact ⟨q,y,lo,hi,scan,entry,fr,rules.trans kl (Nat.le_trans lj jq) left
    (rules.trans lj jq mid right)⟩

end Kernel.Proofs.Direct.ProcessPipeVisit.Restart
