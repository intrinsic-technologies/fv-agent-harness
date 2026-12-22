import Kernel.Proofs.UserCopyExecBody
import Kernel.Proofs.UserCopyExecLoad
import Kernel.Proofs.UserCopyExecRestore

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {k j t n l : Nat} {i : Fin 16} {ip : Addr}

theorem ExecMapped.contextChecked (v : ExecMapped w e sig b i j a n t d)
    (cut : CommitInput w e sig b k i ip j a) (words : ExecReplyWords i a.cpu.external)
    (entry : PhysicalEntry ServiceVisits w e sig b k i) (other : i ≠ 0)
    (p : ExecProgress w e sig b k i t d) (active : CopyGuard.Active (traceWith e sig b) i t) :
    ∃ cost, Resume.PlanCost e sig (CopyGuard.PhysicalTick VisitInvariant w e sig b) cost t d
      (fun l f => ExecFreshVisit w e sig b k i l f ∧ ExecProgress w e sig b k i l f) := by
  obtain ⟨m,_,stack⟩ := v.stackPlanChecked cut
  have first := stack.map (Q := CopyGuard.WithSite e sig i (ExecBodyStep w e sig b i))
    fun _ _ _ _ _ h => ⟨.inr (.inr (.inl h.1)),h.2⟩
  have run := p.bodyChecked (Q := ExecVectors w e sig b i j a n) entry other active first
  refine ⟨m + (execResetCost + 62),run.bind (m := execResetCost + 62) ?_⟩
  rintro l f ⟨live,vec,progress⟩
  have reset := Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecVectors.resetPlanQ
    vec cut
  have start := CopyGuard.Caller.PlanCost.map reset (Q := ExecBodyStep w e sig b i)
    fun _ _ _ _ _ s => .inr (.inr (.inl s))
  have next := progress.bodyChecked (Q := ExecIndexed w e sig b i j a f.cpu.external)
    entry other live start
  refine next.bind (m := 62) ?_
  rintro q y ⟨_,idx,prog⟩
  have rest := CopyGuard.NoPlan.map (idx.finishChecked vec cut words)
    (Q := ExecBodyStep w e sig b i) fun _ _ _ _ _ s => .inr (.inr s)
  exact prog.bodyOther (Q := ExecFreshVisit w e sig b k i) entry other rest

theorem ExecImageVisit.scheduleChecked (v : ExecImageVisit w e sig b k i j a n l c)
    (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (nr : (regRax (traceWith e sig b k).cpu).toNat = 23)
    (src : LiveQueueCut e sig b k (traceWith e sig b k))
    (cut : CommitInput w e sig b k i ip j a) (other : i ≠ 0)
    (words : ExecReplyWords i a.cpu.external) (p : ExecProgress w e sig b k i l c)
    (active : CopyGuard.Active (traceWith e sig b) i l) :
    ∃ cost, Resume.PlanCost e sig (CopyGuard.PhysicalTick VisitInvariant w e sig b) cost l c
      (ExecLiveResult w e sig b k i) := by
  obtain ⟨m,load⟩ := v.loadChecked cut entry.here.boot
  have run := p.bodyChecked (Q := ExecLoadOutcome w e sig b i j a n) entry other active load
  suffices ∃ r, Resume.PlanCost e sig (CopyGuard.PhysicalTick VisitInvariant w e sig b) (m+r) l c
      (ExecLiveResult w e sig b k i) by
    obtain ⟨r,plan⟩ := this
    exact ⟨m+r,plan⟩
  apply RunGuardCold.Cost.bindVariable run
  rintro t d ⟨live,done|failed,prog⟩
  · obtain ⟨r,tail⟩ := done.contextChecked cut words entry other prog live
    exact ⟨r,tail.weaken fun out => out.1.stopQ entry nr src cut out.2⟩
  · obtain ⟨r,_,tail⟩ := failed.stopChecked entry nr src cut words prog
    exact ⟨r,tail⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
