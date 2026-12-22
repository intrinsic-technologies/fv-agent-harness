import Kernel.Proofs.FamilyExecSlotRestoreTick
import Kernel.Proofs.FamilyExecSlotRestoreSeg
import Kernel.Proofs.FamilyExecSlotFx
import Kernel.Proofs.FamilyExecQueueOwnerWords
import Kernel.Proofs.FamilyExecSlotFreshWords
import Kernel.Proofs.FamilyExecQueueLoadWords

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b d : PlatformState} {k j n t : Nat} {ip : Addr}

theorem ExecVectors.restorePlanQ (v : ExecVectors w e sig b i j a n t d)
    (cut : CommitInput w e sig b k i ip j a) :
    Resume.PlanCost e sig (ExecRestoreTickS i w e sig) (execResetCost + (7 + 15)) t d (fun l f =>
      ExecSegmented w e sig b i j a d.cpu.external l f ∧
        Frame ExecLoadQueueBytes d.cpu.external f.cpu.external) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have reset := (v.resetPlanQ cut).map (Q := ExecRestoreTickS i w e sig) fun _ _ _ _ _ s => .inl s
  refine reset.bind (m := 7 + 15) ?_
  rintro l1 c1 ⟨idx,fr1⟩
  have call := (idx.ownerPlanQ v cut).map (Q := ExecRestoreTickS i w e sig)
    fun _ _ _ _ _ s => .inl (.inl s)
  refine call.bind (m := 15) ?_
  rintro l2 c2 ⟨⟨state,entry⟩,fr2⟩
  refine ((state.segmentPlanQ here.boot entry).map fun _ _ _ _ _ s => .inr s).weaken ?_
  rintro l3 c3 ⟨seg,fr3⟩
  exact ⟨seg,(fr1.mono (Q := ExecLoadQueueBytes) fun _ hp => hp).trans
    ((fr2.mono (Q := ExecLoadQueueBytes) fun _ hp => hp).trans
      (fr3.mono (Q := ExecLoadQueueBytes) fun _ hp => hp))⟩

theorem ExecVectors.freshPlanQ (vec : ExecVectors w e sig b i j a n t d)
    (cut : CommitInput w e sig b k i ip j a) (words : ExecReplyWords i a.cpu.external) :
    Resume.PlanCost e sig (ExecRestoreTickS i w e sig) execFreshCost t d (fun l f =>
      ExecFreshVisit w e sig b k i l f ∧ Frame ExecLoadQueueBytes d.cpu.external f.cpu.external) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  refine (vec.restorePlanQ cut).bind (m := 3 + 37) ?_
  rintro l1 c1 ⟨v,fr1⟩
  have tail : Resume.PlanCost e sig (ExecLeafTick w e sig) (3 + 37) l1 c1 (fun l f =>
      ExecFreshVisit w e sig b k i l f ∧ Frame ExecLoadQueueBytes c1.cpu.external f.cpu.external) := by
    refine (v.breakPlanQ vec here.boot).bind (m := 37) ?_
    rintro l2 c2 ⟨written,fr2⟩
    refine (written.freshPlanQ vec cut words).weaken ?_
    rintro l3 c3 ⟨fresh,fr3⟩
    exact ⟨fresh,(fr2.mono (Q := ExecLoadQueueBytes) fun _ hp => hp).trans
      (fr3.mono (Q := ExecLoadQueueBytes) fun _ hp => hp)⟩
  refine (tail.map fun _ _ _ _ _ s => .inl (.inl s)).weaken ?_
  rintro l4 c4 ⟨fresh,fr⟩
  exact ⟨fresh,fr1.trans fr⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
