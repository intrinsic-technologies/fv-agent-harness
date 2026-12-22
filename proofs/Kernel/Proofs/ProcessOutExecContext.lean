import Kernel.Proofs.ProcessOutExecRestorePlan
import Kernel.Proofs.ProcessOutExecSegments

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Exec
open Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open SlotModel.ProcessRun.Family
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

theorem contextMeta : ContextMeta := by
  intro w e sig b k i j a n t d ip mapped cut
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  obtain ⟨m,_,stack⟩ :=
    Kernel.Proofs.ProcessOutExecPlans.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecMapped.stackPlanQ
      mapped cut
  have first := Cost.map stack (Q := ExecBodyStep w e sig b i)
    fun _ _ _ _ _ h => .inr (.inr (.inl h))
  refine ⟨m + (execResetCost + (7 + (15 + 3))),
    Cost.bind first (m := execResetCost + (7 + (15 + 3))) ?_⟩
  rintro u z ⟨vec,fr⟩
  have reset :=
    Kernel.Proofs.ProcessOutExecPlans.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecVectors.resetPlanQ
      vec cut
  refine Cost.bind (m := 7 + (15 + 3)) (Cost.map reset (Q := ExecBodyStep w e sig b i) fun _ _ _ _ _ h =>
    .inr (.inr (.inl h))) ?_
  rintro l₁ c₁ ⟨idx,fr₁⟩
  have owner :=
    Kernel.Proofs.ProcessOutExecPlans.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecIndexed.ownerPlanQ
      idx vec cut
  refine Cost.bind (m := 15 + 3) (Cost.map owner (Q := ExecBodyStep w e sig b i) fun _ _ _ _ _ h =>
    .inr (.inr (.inl (.inl h)))) ?_
  rintro l₂ c₂ ⟨⟨state,entry⟩,fr₂⟩
  have segment :=
    Kernel.Proofs.ProcessOutExecSegmentReplay.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecRestoring.segmentPlanQ
      state here.boot entry
  refine Cost.bind (m := 3) (Cost.map segment (Q := ExecBodyStep w e sig b i) fun _ _ _ _ _ h =>
    .inr (.inr (.inr h))) ?_
  rintro l₃ c₃ ⟨v,fr₃⟩
  have stores :=
    Kernel.Proofs.ProcessOutExecPlans.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecSegmented.breakPlanQ
      v vec here.boot
  refine Cost.weaken (Cost.map stores (Q := ExecBodyStep w e sig b i) fun _ _ _ _ _ h =>
    .inr (.inr (.inl (.inl h)))) ?_
  rintro l₄ c₄ ⟨written,fr₄⟩
  exact ⟨⟨u,z,vec,written⟩,(fr.mono (Q := ExecLoadQueueBytes) fun _ hp => hp).trans
    ((fr₁.mono (Q := ExecLoadQueueBytes) fun _ hp => hp).trans
      ((fr₂.mono (Q := ExecLoadQueueBytes) fun _ hp => hp).trans
        ((fr₃.mono (Q := ExecLoadQueueBytes) fun _ hp => hp).trans
          (fr₄.mono (Q := ExecLoadQueueBytes) fun _ hp => hp))))⟩

theorem contextBefore : ContextBefore := contextBeforeOf contextMeta

end Kernel.Proofs.Direct.ProcessOutside.Exec
