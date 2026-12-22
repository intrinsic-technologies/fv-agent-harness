import Harness.Proofs.Guarantees.ReplyHistoryRoute
import Harness.Proofs.Headline.Failures

set_option autoImplicit false
namespace Harness.Proofs.ReplyHistory
open JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu

theorem failedRead : FailedRead := by
  intro pre used
  have none := FailedRefill.none pre used
  exact ⟨(FailedRefill.unchanged pre).trans none,none⟩

end Harness.Proofs.ReplyHistory
