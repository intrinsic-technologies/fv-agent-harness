import Kernel.Proofs.ProcessFileBytesReapFrames
import Kernel.Proofs.ProcessFileBytesRetry
import Kernel.Proofs.ProcessFileBytesPlans

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessSwitch (Approach IssueBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x : PlatformState} {j k t : Nat} {i : Fin 16}

theorem fromApproach (history : UserScans) (schedule : ScanBound)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (cov : CoveredPrefix e sig b t) (adj : Adjacent (traceWith e sig b) j t)
    (lo : j < k) (hi : k ≤ t) (start : Approach w e sig b k x)
    (kept : Protected (traceWith e sig b) (j+1) k)
    (peers : ∀ v, Blocked x v → v ≠ i ∧
      Frame (IssueBytes v) (traceWith e sig b j).cpu.external x.cpu.external) :
    Backward (traceWith e sig b) (j+1) t := by
  have old := history ent.here.boot ent.start.covered ent.src.user.cpu.ready.slot.user.cpl
  have scan := old.peers ent lo hi adj peers
  have tail := (schedule cov adj.later start scan hi
    (fun r kr rt => adj.quiet r (Nat.lt_of_lt_of_le lo kr) rt)).1
  obtain ⟨_,_,facts,_⟩ := start
  refine (kept.backward (entryInvariant ent)).trans (tail ?_).2 hi
  rw [facts.actual]
  exact facts.resources.tables.boot.fs

end Kernel.Proofs.Direct.ProcessFileBytes
