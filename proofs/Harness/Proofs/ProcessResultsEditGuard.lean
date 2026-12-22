import Harness.Proofs.ProcessResultsEdit
import Harness.Proofs.ProcessResultsDispatchReturn
import Harness.Proofs.ProcessResultsStatGuardSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Edit
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness

theorem EditReply.guarded {s t : CPU} {result : Bool × Bytes} (h : EditReply s t result)
    (failure : Stat.GuardedAt207a) : ∃ u, Away t u ∧ Output s u result := by
  cases h with
  | done path out => exact ⟨_,path,out⟩
  | error path slots p buf room low name code data clean len =>
    obtain ⟨v,route,out⟩ := failure p buf room low name code data clean len
    exact ⟨v,path.join route,prepend slots out⟩

theorem guardedChmod (error : Stat.GuardedAt207a) : GuardedChmod := by
  intro r k e s t f a m entry tool mode ret bytes
  exact (chmodReply entry tool mode ret bytes).guarded error

theorem guardedRename (error : Stat.GuardedAt207a) : GuardedRename := by
  intro r k e s t f a dst entry tool second ret bytes
  exact (renameReply entry tool second ret bytes).guarded error

theorem RejectedMode.guarded {s t : CPU} {value : Bool × Bytes} (h : RejectedMode s t value) (format : RejectFormat) :
    ∃ u, Away t u ∧ Output s u value := by
  cases h with
  | ready path slots p buf room dst read msg pos fits =>
    obtain ⟨v,route,out⟩ := format p buf room dst read msg fits
    exact ⟨v,path.join route,prepend slots (deniedOutput room pos out)⟩

theorem guardedReject (format : RejectFormat) : GuardedReject := by
  intro s t f a entry _ _ h
  exact (rejectedMode entry h).guarded format

end JobChannel.HTTPS.Agent.ProcessResults.Edit
