import Harness.Proofs.ProcessTransportHighSysReadSpec
import Harness.Proofs.ProcessTransportHighSysPipe

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

theorem readSent : ReadSentFromJournal := by
  intro quiet r k n i m p s hor view user lo hi req rd step
  obtain ⟨_,hist,_⟩ := view.pipes
  rw [Nat.add_sub_cancel_left] at hist
  apply quiet hor.kernel hor.cov hist lo hi user
  have visit : ∃ j, Retries r (k+i) j s ∧ Away r.state 0 j (k+m) := by
    rcases step with ⟨j,_,retry,gap⟩ | ⟨_,_,back⟩
    · exact ⟨j,retry,gap⟩
    · obtain ⟨j,retry,_,ret⟩ := back.issue
      exact ⟨j,retry,ret.next.away⟩
  obtain ⟨j,retry,gap⟩ := visit
  intro a low high call
  rw [retry.issueTime gap low high call,req.numberAt retry.here,rd]
  decide

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
