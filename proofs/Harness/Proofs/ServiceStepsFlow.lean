import Harness.Spec.Service.Main
import Harness.Spec.Service.MainHeader
import Harness.Spec.Service.HistoryModel
import Harness.Proofs.ServiceHistoryPolicy
import Harness.Spec.Service.HistoryField
import Harness.Spec.Service.Http
import Harness.Proofs.ServiceHistoryReply

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Main
open _root_.JobChannel.Harness Disclosure

def view (key : Option Bytes) (s : Book) : Stage :=
  if key.isSome then .active s else .stopped s none

structure Balance (j : Settings) (s : Book) (r : Loop) : Prop where
  inv : History.Bound j s r.history
  turn : r.turn = s.log.length
  credit : charged s.log + r.remaining = allowance

def AtRead (j : Settings) (key : Option Bytes) (u : Stage) (read sent : Bytes)
    (r : Loop) (left : Bytes) :=
  ∃ s : Book, Balance j s r ∧ u = view key s ∧ read = requests s ++ left ∧
    sent = replyPipe (received s)

def Matched (j : Settings) (key : Option Bytes) (u : Stage) (read sent : Bytes) :
    Cursor → Prop
  | .init => u = view key emptyBook ∧ read = [] ∧ sent = []
  | .header r xs => AtRead j key u read sent r xs
  | .body r n xs => ∃ hdr, parseHeader hdr = some n ∧ AtRead j key u read sent r (hdr ++ xs)
  | .gate r q => fits requestMax q.length ∧
      AtRead j key u read sent r (Frame.request q).bytes
  | .post r q wire =>
      key.isSome = true ∧ ∃ s : Book, Balance j s r ∧ u = .active s ∧
        s.phase = .reading ⟨j.site,j.runId,r.turn-1,q,wire⟩ ∧ read = requests s ∧
        sent = replyPipe (received s)
  | .write resume xs body =>
      u.out = sent ++ xs ++ body ∧
        ∀ r, resume = some r → ∃ s : Book, Balance j s r ∧ u = .active s ∧
          key.isSome = true ∧ read = requests s
  | .cleanup _ | .exit _ => True

def Advances (j : Settings) (peer : Receipts) (key : Option Bytes)
    (u : Stage) (read sent : Bytes) (e : Effect) :=
  ∃ v, Move j peer read u e.event v ∧ Next sent e.reply u.out ∧
    Matched j key v (read ++ e.request) (sent ++ e.reply) e.next

variable {j : Settings} {s : Book} {r : Loop} {key : Option Bytes} {pc : Cursor}
  {u : Stage} {read sent q xs chunk body : Bytes} {peer : Receipts} {n : Nat}

theorem cleanup (u : Stage) (rc : Nat) :
    Advances j peer key u read sent { next := .cleanup rc } :=
  ⟨_,.tick,List.nil_prefix,trivial⟩

end JobChannel.HTTPS.Agent.ServiceElf.Main
