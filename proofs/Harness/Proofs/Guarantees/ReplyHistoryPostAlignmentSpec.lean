import Harness.Proofs.Guarantees.ReplyHistoryStages

set_option autoImplicit false
namespace Harness.Proofs.ReplyHistory.Align

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf

def Pair (check : RoomCheck) : Prop :=
  ∀ {r s : KernelRun} {k n j m : Nat} {prior : Bytes} {h g : History.State}
    {q q2 : Bytes} {bs cs : List Bytes} (replies : List Bytes),
    Measured check r k n replies.length prior h q bs false →
    Measured check s j m replies.length prior g q2 cs true →
    Reached (History.check h q).1 (Http.response bs) →
    Reached (History.check g q2).1 (Http.response cs) →
    bs.flatten = cs.flatten → Http.response bs = Http.response cs →
    (History.check g q2).2.length < (History.check h q).2.length →
    ∃ x y, (tlsAttempts r k n)[replies.length]? = some x ∧
      (tlsAttempts s j m)[replies.length]? = some y ∧
      x.reads.reverse.flatten = y.reads.reverse.flatten ∧ y.body.length < x.body.length ∧
      check r k n prior x (Decode.fn (Http.response cs)).2.length false ∧
      check s j m prior y (Decode.fn (Http.response cs)).2.length true

end Harness.Proofs.ReplyHistory.Align
