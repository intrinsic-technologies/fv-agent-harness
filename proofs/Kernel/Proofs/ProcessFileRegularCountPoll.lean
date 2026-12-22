import Kernel.Proofs.ProcessFileRegularCountRetry
import Kernel.Proofs.FamilyVectorsPollReap
import Kernel.Proofs.UserCopyReplay

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Guarantees
open SlotModel.Borrow.Poll (RetryPollKept retryPollKept_intro)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem pollSupport {t : Addr} {i : Fin 16} (stack : SlotModel.Borrow.Poll.Stack t)
    {p : Addr} (hp : support p) : RetryPollKept t i p := by
  have := inside hp
  refine retryPollKept_intro stack (.inl (by omega)) ?_
  intro v hit
  rcases hp with (inode | ⟨k,row⟩ | ⟨u,home⟩) | ⟨u,word⟩
  · omega
  · unfold Window at row
    omega
  · unfold Window at home
    by_cases le : u.val ≤ v.val <;> omega
  unfold Window at word
  by_cases le : u.val ≤ v.val <;> omega

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
copy_replay Kernel.Proofs.RegularPoll [
  Kernel.Proofs.Direct.RunGuardCold.ReapStable =>
    Kernel.Proofs.Direct.ProcessFiles.Regular.Holders.support,
  Kernel.Proofs.Direct.SlotModel.Borrow.Poll.reap_retryPollKept =>
    Kernel.Proofs.Direct.ProcessFiles.Regular.Holders.pollSupport
] in Kernel.Proofs.Direct.SlotModel.Borrow.Poll.pollStrongZeroXZR
  Kernel.Proofs.Direct.SlotModel.Borrow.Poll.pollStrongSlotSR

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open SlotModel.Schedule (roundSlot)
open Kernel.Proofs.RegularPoll.Kernel.Proofs.Direct.SlotModel.Borrow.Poll
  (pollStrongZeroXZR pollStrongSlotSR)
set_option autoImplicit false

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
