import Kernel.Proofs.ProcessFileBytesPlans
import Kernel.Proofs.ProcessFilesArrival

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold.Fresh (RepliedW)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore true

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b h : PlatformState} {i j l n num cost : Nat} {ip : Addr} {v : Slot}
    {P D : Check} {R : Resume.Post}

theorem fromBody (answer : ProcessFilePool.WideAnswer) (schedule : ResumeAnswer)
    (ent : PhysicalEntry LiveQueueVisits w e sig b i v)
    (call : IssuedCall w e sig b i v n ip)
    (cov : CoveredPrefix e sig b j) (adj : Adjacent (traceWith e sig b) i j)
    (before : i < l) (bound : l ≤ j) (actual : traceWith e sig b l = h)
    (front : ∀ u k, i+1 ≤ k → k < l →
      Frame (Region u) (traceWith e sig b k).cpu.external (traceWith e sig b (k+1)).cpu.external)
    (body : Resume.PlanCost e sig P cost l h R) (positive : 0 < cost)
    (priv : ∀ {k a c o}, P k a c o → a.cpu.CPL = 0)
    (result : ∀ {t c}, R t c → Span e sig P l h t c →
      RepliedW w e sig b i v ip t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
      (traceWith e sig b t = c → Protected (traceWith e sig b) l t)) :
    Backward (traceWith e sig b) (i+1) j := by
  have atL := cov.mono bound
  obtain ⟨t,c,span,le,_,elapsed,post⟩ :=
    KeyHandoff.before_user body.history.toPrefix actual atL priv bound adj.later
  obtain ⟨rp,nb,surviving⟩ := result post span
  obtain ⟨_,state,_⟩ := span.traced actual atL
  subst c
  have keep : Protected (traceWith e sig b) (i+1) t := by
    intro u live k lo hi
    rcases Nat.lt_or_ge k l with early | late
    · exact front u k lo early
    exact surviving rfl u live k late hi
  have tail := afterReply answer schedule ent call rp nb (by omega) cov adj le
  exact (keep.backward (entryInvariant ent)).trans tail le

theorem fromArrival (ent : PhysicalEntry LiveQueueVisits w e sig b i v)
    (cov : CoveredPrefix e sig b j) (adj : Adjacent (traceWith e sig b) i j)
    (dispatch : Resume.PrefixPlan e sig D (i+1) (traceWith e sig b (i+1))
      (ProcessFiles.Arrived w e sig b i v ip num))
    (priv : ∀ {k a c o}, D k a c o → a.cpu.CPL = 0)
    (keep : ∀ {k a c o}, D k a c o → ∀ u, Frame (Region u) a.cpu.external c.cpu.external)
    (body : ∀ {l h}, PhysicalEntry LiveQueueVisits w e sig b i v →
      ProcessFiles.Arrived w e sig b i v ip num l h →
      i < l → l ≤ j → traceWith e sig b l = h →
      (∀ u k, i+1 ≤ k → k < l →
        Frame (Region u) (traceWith e sig b k).cpu.external (traceWith e sig b (k+1)).cpu.external) →
      Backward (traceWith e sig b) (i+1) j) : Backward (traceWith e sig b) (i+1) j := by
  have atStart := cov.mono adj.order
  obtain ⟨l,h,span,bound,arrived⟩ :=
    KeyHandoff.before_user dispatch rfl atStart priv adj.order adj.later
  have before : i < l := span.fold (fun k _ => i < k) (Nat.lt_succ_self _)
    fun _ _ _ _ old _ _ => Nat.lt_succ_of_lt old
  obtain ⟨_,actual,steps⟩ := span.traced rfl atStart
  exact body ent arrived before bound actual (fun u k lo hi => keep (steps k lo hi) u)

end Kernel.Proofs.Direct.ProcessFileBytes
