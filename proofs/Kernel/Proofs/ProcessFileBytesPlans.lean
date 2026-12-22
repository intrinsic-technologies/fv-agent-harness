import Kernel.Proofs.ProcessFileBytesAnswer
import Kernel.Proofs.ProcessFileBytesSurvivors

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Checked.Execution Kernel.Proofs.KernelObjects.Ramfs
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x : PlatformState} {i j l : Nat} {v : Slot} {P : Check}

theorem entryInvariant (ent : PhysicalEntry LiveQueueVisits w e sig b i v) :
    RamfsInv FsRun.poolWords (traceWith e sig b (i+1)).cpu.external := by
  have fr := Kept.user (s := traceWith e sig b) (i := i) ent.log.frame
  exact (Preserves.step (s := traceWith e sig b) (i := i) fr.tables fr.pool
    ent.src.resources.tables.boot.fs).1

theorem fromAnswer (schedule : ResumeAnswer) (ent : PhysicalEntry LiveQueueVisits w e sig b i v)
    (cov : CoveredPrefix e sig b j) (adj : Adjacent (traceWith e sig b) i j)
    (before : i < l) (bound : l ≤ j) (actual : traceWith e sig b l = x)
    (stopped : Stopped w e sig b i v l x) (protectedRows : Protected (traceWith e sig b) (i+1) l) :
    Backward (traceWith e sig b) (i+1) j :=
  (protectedRows.backward (entryInvariant ent)).trans
    (schedule ent stopped actual cov before bound adj) bound

theorem fromPlan (schedule : ResumeAnswer) (ent : PhysicalEntry LiveQueueVisits w e sig b i v)
    (cov : CoveredPrefix e sig b j) (adj : Adjacent (traceWith e sig b) i j)
    (plan : Resume.PrefixPlan e sig P (i+1) (traceWith e sig b (i+1)) (Stopped w e sig b i v))
    (priv : ∀ {k a c o}, P k a c o → a.cpu.CPL = 0)
    (keep : ∀ {k a c o}, P k a c o → ∀ u, Frame (Region u) a.cpu.external c.cpu.external) :
    Backward (traceWith e sig b) (i+1) j := by
  have atStart := cov.mono adj.order
  obtain ⟨m,d,span,bound,stopped⟩ :=
    KeyHandoff.before_user plan rfl atStart priv adj.order adj.later
  have before : i < m := span.fold (fun k _ => i < k) (Nat.lt_succ_self _)
    fun _ _ _ _ old _ _ => Nat.lt_succ_of_lt old
  obtain ⟨_,actual,steps⟩ := span.traced rfl atStart
  exact fromAnswer schedule ent cov adj before bound actual stopped
    (fun u _ k lo hi => keep (steps k lo hi) u)

end Kernel.Proofs.Direct.ProcessFileBytes
