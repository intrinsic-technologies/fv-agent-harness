import Harness.Spec.Service.HistoryModel
import Harness.Proofs.ServiceHistoryPolicy
import Harness.Spec.Service.HistoryField

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.History
open _root_.JobChannel.Harness Provider Disclosure

variable {old fresh : List Bytes} {id raw : Bytes} {items : List Item}

theorem readBatch {a : Answer} (decoded : decode id raw = some a) :
    readItems a.body = some a.items := by
  have ok := (decode_sound decoded).valid
  have right := validate_complete ok
  unfold validate at right
  split at right <;> try contradiction
  rename_i got
  split at right <;> try contradiction
  cases right
  exact got

variable {j : Settings} {peer : Receipts} {s : Book} {h : State} {p : Post}
  {decodeRaw : Decoder} {a : Answer}

end JobChannel.HTTPS.Agent.ServiceElf.History
