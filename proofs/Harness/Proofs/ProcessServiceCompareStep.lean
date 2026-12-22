import Harness.Proofs.ProcessServiceCompareModel
import Harness.Proofs.Guarantees.ReplyHistoryLocated

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessServiceCompare

open Harness.Spec.Headline
open Harness.Proofs.ReplyHistory
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf

variable {r s : KernelRun} {k n j m : Nat} {prior q q' body body' : Bytes}
    {h g next next' : History.State} {bs cs : List Bytes}

private theorem nonempty (left : Accepted r k n prior h q bs next body) :
    body ≠ [] := by
  intro empty
  subst body
  have bad := left.frame
  change false = true at bad
  contradiction

theorem convertedNonempty (left : Accepted r k n prior h q bs next body) :
    (History.reply Decode.fn (History.check h q).1 (Http.response bs)).2 ≠ [] := by
  rw [left.converted]
  exact nonempty left

theorem acceptedPair (aligned : Aligned h g) (same : bs.flatten = cs.flatten)
    (left : Accepted r k n prior h q bs next body)
    (right : Accepted s j m prior g q' cs next' body') :
    body = body' ∧ Aligned next next' := by
  have raw := left.used.sameResponse left.parsed same right.valid
  have other := right.converted
  rw [raw] at other
  have comp := (compareConversion aligned left.admitted right.admitted (convertedNonempty left)).2
  rw [left.converted, other] at comp
  rcases comp with ok | fail
  · exact ok
  · exact (nonempty right fail.1).elim

theorem refusedPair {check : RoomCheck} {turn : Nat}
    (aligned : Aligned h g) (same : bs.flatten = cs.flatten)
    (left : Accepted r k n prior h q bs next body)
    (posted : (History.check g q').2 ≠ []) (valid : Http.Cpu.PositiveReads cs)
    (right : Rejection check s j m turn prior g q' cs) :
    (∃ reason, readClockRejected s j m prior reason) ∨
    (Measured check s j m turn prior g q' cs false ∧
      Http.response cs = Http.response bs ∧
      body = (Decode.fn (Http.response bs)).1 ∧
      CrossesCapacity (History.check h q).2 (History.check g q').2
        body (Decode.fn (Http.response bs)).2) := by
  have raw := left.used.sameResponse left.parsed same valid
  rcases right with rejected | empty | ⟨failure, test⟩
  · exact .inl rejected
  · exact (left.parsed (raw.symm.trans empty)).elim
  · rw [raw] at failure
    have comp := compareConversion aligned left.admitted posted (convertedNonempty left)
    dsimp only at comp
    rw [left.converted] at comp
    obtain ⟨batch,ok | cap⟩ := comp
    · exact (nonempty left (ok.1.trans failure)).elim
    · refine .inr ⟨test, raw, batch, ?_⟩
      rw [show body = _ from batch]
      exact cap.2

end Harness.Proofs.ProcessServiceCompare
