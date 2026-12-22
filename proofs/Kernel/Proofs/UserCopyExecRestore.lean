import Kernel.Proofs.FamilyExecSlotRestore
import Kernel.Proofs.UserCopyExecStack
import Kernel.Proofs.UserCopyExecSegments
import Kernel.Proofs.UserCopyExecFailed

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

copy_other_replay Kernel.Proofs.CopyTrack [] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execResetCall
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execResetStores
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execModeIndex

fs_handler [] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecVectors.resetPlanQ

copy_plain_replay Kernel.Proofs.CopyExecFailed [
  Kernel.Proofs.Direct.NetRun.Pid.Checked => Kernel.Proofs.Direct.CopyGuard.Fs.Mark,
  Kernel.Proofs.Direct.NetRun.Pid.stamp => Kernel.Proofs.Direct.CopyGuard.Fs.stamp,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof =>
    Kernel.Proofs.Direct.CopyGuard.Fs.Proof,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execDriverLeaf =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execDriverLeafChecked
] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecIndexed.ownerPlanQ
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecSegmented.breakPlanQ
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecCommitted.freshPlanQ

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d : PlatformState} {k j n t l : Nat} {ip : Addr}

theorem ExecIndexed.finishChecked (idx : ExecIndexed w e sig b i j a d.cpu.external l c)
    (vec : ExecVectors w e sig b i j a n t d)
    (cut : CommitInput w e sig b k i ip j a) (words : ExecReplyWords i a.cpu.external) :
    CopyGuard.NoPlan e sig (ExecRestoreTickS i w e sig) (7 + (15 + (3 + 37))) l c (fun q y =>
      ExecFreshVisit w e sig b k i q y ∧ Frame ExecLoadQueueBytes c.cpu.external y.cpu.external) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have first := Kernel.Proofs.CopyExecFailed.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecIndexed.ownerPlanQ
    idx vec cut
  refine (CopyGuard.NoPlan.map first (Q := ExecRestoreTickS i w e sig)
    (fun _ _ _ _ _ s => .inl (.inl s))).bind (m := 15 + (3 + 37)) ?_
  rintro l₁ c₁ ⟨⟨state,entry⟩,fr₁⟩
  have seg := Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecRestoring.segmentPlanQ
    state here.boot entry
  refine (CopyGuard.NoPlan.map seg (Q := ExecRestoreTickS i w e sig)
    (fun _ _ _ _ _ s => .inr s)).bind (m := 3 + 37) ?_
  rintro l₂ c₂ ⟨v,fr₂⟩
  have brk := Kernel.Proofs.CopyExecFailed.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecSegmented.breakPlanQ
    v vec here.boot
  refine (CopyGuard.NoPlan.map brk (Q := ExecRestoreTickS i w e sig)
    (fun _ _ _ _ _ s => .inl (.inl s))).bind (m := 37) ?_
  rintro l₃ c₃ ⟨written,fr₃⟩
  have last := Kernel.Proofs.CopyExecFailed.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecCommitted.freshPlanQ
    written vec cut words
  refine (CopyGuard.NoPlan.map last (Q := ExecRestoreTickS i w e sig)
    (fun _ _ _ _ _ s => .inl (.inl s))).weaken ?_
  rintro l₄ c₄ ⟨fresh,fr₄⟩
  exact ⟨fresh,(fr₁.mono (Q := ExecLoadQueueBytes) fun _ h => h).trans
    ((fr₂.mono (Q := ExecLoadQueueBytes) fun _ h => h).trans
      ((fr₃.mono (Q := ExecLoadQueueBytes) fun _ h => h).trans
        (fr₄.mono (Q := ExecLoadQueueBytes) fun _ h => h)))⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
