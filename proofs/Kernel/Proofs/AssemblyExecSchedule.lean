import Kernel.Proofs.AssemblyExecLiveStop
import Kernel.Proofs.FamilyExecSlotStrings
import Kernel.Proofs.FamilyExecSlotRestore

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d f : PlatformState} {k j t n l : Nat} {i : Fin 16} {ip : Addr} {o : StepObs}

theorem ExecMapped.contextQ (v : ExecMapped w e sig b i j a n t d)
    (cut : CommitInput w e sig b k i ip j a) (words : ExecReplyWords i a.cpu.external) :
    ∃ cost, Resume.PlanCost e sig (ExecBodyStep w e sig b i) cost t d (fun l f =>
      ExecFreshVisit w e sig b k i l f ∧ Frame ExecLoadQueueBytes d.cpu.external f.cpu.external) := by
  obtain ⟨m,_,stack⟩ := v.stackPlanQ cut
  have first := stack.map (Q := ExecBodyStep w e sig b i)
    fun _ _ _ _ _ h => .inr (.inr (.inl h))
  refine ⟨m + execFreshCost,first.bind (m := execFreshCost) ?_⟩
  rintro l f ⟨vec,fr⟩
  have restore := (vec.freshPlanQ cut words).map (Q := ExecBodyStep w e sig b i)
    fun _ _ _ _ _ h => .inr (.inr h)
  exact restore.weaken fun out => ⟨out.1,fr.trans out.2⟩

theorem ExecImageVisit.scheduleQ (v : ExecImageVisit w e sig b k i j a n l c)
    (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (nr : (regRax (traceWith e sig b k).cpu).toNat = 23)
    (src : LiveQueueCut e sig b k (traceWith e sig b k))
    (cut : CommitInput w e sig b k i ip j a) (other : i ≠ 0)
    (words : ExecReplyWords i a.cpu.external) (p : ExecProgress w e sig b k i l c) :
    ∃ cost, Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) cost l c
      (ExecLiveResult w e sig b k i) := by
  obtain ⟨m,load⟩ := v.loadQ cut entry.here.boot
  have run := p.body (Q := ExecLoadOutcome w e sig b i j a n) entry other load
  suffices ∃ r, Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) (m+r) l c
      (ExecLiveResult w e sig b k i) by
    obtain ⟨r,plan⟩ := this
    exact ⟨m+r,plan⟩
  apply RunGuardCold.Cost.bindVariable run
  rintro t d ⟨done|failed,prog⟩
  · obtain ⟨r,context⟩ := done.contextQ cut words
    have tail := prog.body (Q := ExecFreshVisit w e sig b k i) entry other context
    exact ⟨r,tail.weaken fun out => out.1.stopQ entry nr src cut out.2⟩
  · obtain ⟨r,_,tail⟩ := failed.stopQ entry nr src cut words prog
    exact ⟨r,tail⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
