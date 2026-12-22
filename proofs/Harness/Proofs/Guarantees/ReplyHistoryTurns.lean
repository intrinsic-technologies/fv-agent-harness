import Harness.Proofs.Guarantees.ReplyHistory
import Harness.Proofs.ProcessCut

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 4096
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ReplyHistory

open Harness.Spec.Headline
open JobChannel (Bytes fits replyMax)
open JobChannel.Harness (Frame)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open Http.Cpu (PositiveReads AllBlocksUsed)
open ServiceObservable (readGroups)

variable {r : KernelRun} {k n : Nat} {h next : History.State}
  {used prior q body raw requests out : Bytes} {bs : List Bytes}
  {groups more : List (List Bytes)}

theorem frame_ok {decode : History.Decoder} (convert : History.reply decode h raw = (next,body))
    (nonempty : body ≠ []) : (Frame.reply body).ok .reply := by
  change decide (((0x11 : UInt8) = 0x11 ∧ fits replyMax body.length) ∨
    ((0x11 : UInt8) = 0x12 ∧ body.length = 0)) = true
  refine decide_eq_true (.inl ⟨rfl,?_⟩)
  unfold History.reply History.deliver at convert
  split at convert
  · split at convert
    · rename_i valid
      have eq : (decode raw).1 = body := by
        split at convert
        · split at convert
          · split at convert
            · exact (Prod.mk.inj convert).2
            · split at convert
              · exact (Prod.mk.inj convert).2
              · exact (nonempty (Prod.mk.inj convert).2.symm).elim
          · exact (nonempty (Prod.mk.inj convert).2.symm).elim
        · exact (nonempty (Prod.mk.inj convert).2.symm).elim
      exact eq ▸ valid
    · exact (nonempty (Prod.mk.inj convert).2.symm).elim
  · exact (nonempty (Prod.mk.inj convert).2.symm).elim

end Harness.Proofs.ReplyHistory
