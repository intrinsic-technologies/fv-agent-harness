import Kernel.Proofs.ProcessFileBytesApproach
import Kernel.Proofs.ProcessOutExecPool
import Kernel.Proofs.ProcessOutExecBody
import Kernel.Proofs.ProcessSwitchExecPeer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes.Image
open ProcessOutside.Exec (WithInodes bodyPool)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun.Family
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {b a d c f z : PlatformState} {k j n l m t u : Nat} {ip : Addr}

theorem body {R : Resume.Post} (hw : valid w)
    (plan : Resume.PlanCost e sig (WithInodes (ExecBodyStep w e sig b i)) n l a R)
    (actual : traceWith e sig b l = a) (cov : CoveredPrefix e sig b l)
    (le : l ≤ m) (user : (traceWith e sig b m).cpu.CPL = 3) :
    ∃ r, l ≤ r ∧ r ≤ m ∧ Protected (traceWith e sig b) l r ∧ R r (traceWith e sig b r) := by
  have framed := plan.toPrefix.map
    (Q := fun _ x y _ => x.cpu.CPL = 0 ∧ ∀ v, Frame (Region v) x.cpu.external y.cpu.external)
    (fun _ _ _ _ edge hit =>
      ⟨(ExecBodyStep.checks hw edge hit.1).2.priv,Region.ofInodes hit.2 (bodyPool hw hit.1)⟩)
  obtain ⟨r,c,path,hi,res⟩ := KeyHandoff.before_user framed actual cov (fun h => h.1) le user
  have lo := path.fold (fun q _ => l ≤ q) (Nat.le_refl _) (fun _ _ _ _ h _ _ => Nat.le.step h)
  obtain ⟨_,eq,ticks⟩ := path.traced actual cov
  subst c
  exact ⟨r,lo,hi,fun v _ q hq h => (ticks q hq h).2 v,res⟩

theorem mapped (history : UserScans) (schedule : ScanBound)
    (context : ProcessOutside.Exec.Context)
    (ent : PhysicalEntry LiveQueueVisits w e sig b k i)
    (cut : CommitInput w e sig b k i ip j a) (words : ExecReplyWords i a.cpu.external)
    (load : ExecMapped w e sig b i j a n t (traceWith e sig b t))
    (cov : CoveredPrefix e sig b m) (adj : Adjacent (traceWith e sig b) k m)
    (kt : k < t) (le : t ≤ m) (front : Protected (traceWith e sig b) (k+1) t) :
    Backward (traceWith e sig b) (k+1) m := by
  obtain ⟨_,restore⟩ := context load cut words
  obtain ⟨r,tr,hi,kept,next,_⟩ := body ent.here.boot.1 restore rfl (cov.mono le) le adj.later
  refine fromApproach history schedule ent cov adj (by omega) hi
    (ProcessSwitch.approachFresh next.toExecFreshReady) (front.trans kept tr) ?_
  intro v blocked
  have ne : v ≠ i := by
    rintro rfl
    exact absurd (next.runnable.symm.trans blocked.1) (by decide)
  exact ⟨ne,(next.survivors v ne).mono fun _ hp => ProcessSwitch.IssueBytes.survivor hp⟩

end Kernel.Proofs.Direct.ProcessFileBytes.Image
