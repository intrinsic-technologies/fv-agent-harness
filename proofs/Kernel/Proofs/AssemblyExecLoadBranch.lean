import Kernel.Proofs.AssemblyExecBody
import Kernel.Proofs.AssemblyExecLoaderResult
import Kernel.Proofs.FamilyExecQueueLoadWords
import Kernel.Proofs.FamilyExecQueueMapWords
import Kernel.Proofs.FamilyExecCommitReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d f : PlatformState} {k j t n l : Nat} {i : Fin 16} {ip : Addr}

theorem ExecBodyStep.continueWith {Q R : Resume.Post}
    (p : Resume.PlanCost e sig (ExecBodyStep w e sig b i) n j a Q)
    (next : ∀ {l c}, Q l c → ∃ m, Resume.PlanCost e sig (ExecBodyStep w e sig b i) m l c R) :
    ∃ cost, Resume.PlanCost e sig (ExecBodyStep w e sig b i) cost j a R := by
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable p next
  exact ⟨n+m,plan⟩

def ExecLoadOutcome (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j : Nat) (a : PlatformState) (n : Nat) :
    Resume.Post := fun l f =>
  ExecMapped w e sig b i j a n l f ∨ ExecFailed w e sig b i j a l f

theorem ExecLoaded.branchQ (v : ExecLoaded w e sig b k i j a n t d)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b) :
    ∃ cost, Resume.PlanCost e sig (ExecBodyStep w e sig b i) cost t d (fun l f =>
      ExecLoadOutcome w e sig b i j a n l f ∧ Frame ExecLoadQueueBytes d.cpu.external f.cpu.external) := by
  obtain ⟨_,_,_,back⟩ := v.result.actual
  rcases back.status with ok | short
  · refine ⟨8 + execMapCost,?_⟩
    have first := (v.firstPlan hb ok).map (Q := ExecBodyStep w e sig b i)
      fun _ _ _ _ _ h => .inr (.inl (.inl h))
    refine first.bind (m := execMapCost) ?_
    rintro l f ⟨leaf,call,base⟩
    obtain ⟨_,post,mt⟩ := leaf.result
    have fr := post.queueFrame mt
    have run := (v.mapStart leaf).mapPlanQ cut hb call base
    apply (run.map (Q := ExecBodyStep w e sig b i) fun _ _ _ _ _ h => .inr (.inl h)).weaken
    rintro q g ⟨done,kept⟩
    exact ⟨.inl (v.mapped done),fr.trans kept⟩
  · have err : (view d).regs[0] ≠ 0 := by rw [short]; decide
    have last := (v.shortPlan hb err).map (Q := ExecBodyStep w e sig b i)
      fun _ _ _ _ _ h => .inr (.inl (.inl h))
    refine ⟨17,last.weaken ?_⟩
    rintro l f ⟨leaf,call⟩
    obtain ⟨_,post,mt⟩ := leaf.result
    obtain ⟨rs,m,saved⟩ := v.saved
    exact ⟨.inr ⟨leaf.toExecKernelVisit,call,v.header.trans (leaf.frame.mono fun _ hp => .inl hp),
      v.replyFrame.trans (leaf.frame.mono fun _ hp => .inr (.inr (.inr (.inr hp)))),
      rs,m,saved.keep (leaf.frame.mono fun _ hp => .inr (.inr (.inr (.inl hp))))⟩,
      post.queueFrame mt⟩

theorem ExecImageVisit.loadQ (v : ExecImageVisit w e sig b k i j a n l c)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b) :
    ∃ cost, Resume.PlanCost e sig (ExecBodyStep w e sig b i) cost l c (fun q y =>
      ExecLoadOutcome w e sig b i j a n q y ∧ Frame ExecLoadQueueBytes c.cpu.external y.cpu.external) := by
  apply ExecBodyStep.continueWith ((v.unmapPlanS cut).map (Q := ExecBodyStep w e sig b i)
    fun _ _ _ _ _ h => .inl h)
  intro t d unmap
  have inode := (unmap.atLoad v hb).inodeResultS cut hb
  apply ExecBodyStep.continueWith (inode.map (Q := ExecBodyStep w e sig b i)
    fun _ _ _ _ _ h => .inr (.inr (.inl (.inr h))))
  rintro r f ⟨loaded,_,_,_,_,_,post,mt,_⟩
  have frame := unmap.queueFrame.trans (execElfQueueFrame post mt.direct)
  obtain ⟨m,plan⟩ := loaded.branchQ cut hb
  exact ⟨m,plan.weaken fun out => ⟨out.1,frame.trans out.2⟩⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
