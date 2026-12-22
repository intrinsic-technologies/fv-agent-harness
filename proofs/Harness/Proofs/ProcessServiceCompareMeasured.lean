import Harness.Proofs.Guarantees.ReplyHistoryPostAlignmentSpec
import Harness.Proofs.ProcessServiceCompareFrames
import Harness.Proofs.ProcessServiceCompareStep

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessServiceCompare

open Harness.Spec.Headline
open Harness.Proofs.ReplyHistory
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf

variable {r s : KernelRun} {k n j m turn : Nat}
    {prior left right q q' body : Bytes}
    {h g next : History.State} {bs cs : List Bytes}

private theorem reachedPair (a : Aligned h g)
    (accepted : Accepted r k n prior h q bs next body)
    (posted : (History.check g q').2 ≠ [])
    (batch : body = (Decode.fn (Http.response bs)).1)
    (cross : CrossesCapacity (History.check h q).2 (History.check g q').2
      body (Decode.fn (Http.response bs)).2) :
    Reached (History.check h q).1 (Http.response bs) ∧
    Reached (History.check g q').1 (Http.response bs) := by
  obtain ⟨ma,_,sa,_⟩ := admitted accepted.admitted
  obtain ⟨mb,_,sb,_⟩ := admitted posted
  obtain ⟨rawFits, batchFits, items, fresh, read, seen⟩ :=
    inspectedBatch (convertedNonempty accepted)
  obtain ⟨⟨other, read', calls⟩, fragment, _⟩ := cross
  rw [batch] at read'
  have eq := Option.some.inj (read'.symm.trans read)
  subst other
  have also : History.inspect items (History.check g q').1.seen = some fresh := by
    rw [sb, ← a.seen, ← sa]
    exact seen
  exact ⟨⟨ma,rawFits,batchFits,items,fresh,read,seen,calls,fragment⟩,
    ⟨mb,rawFits,batchFits,items,fresh,read,also,calls,fragment⟩⟩

theorem compareError (pair : Align.Pair historyCheck)
    (shared : Shared r k n s j m turn prior left right)
    (aligned : Aligned h g) (same : bs.flatten = cs.flatten)
    (accepted : Accepted r k n prior h q bs next body)
    (success : Measured historyCheck r k n turn prior h q bs true)
    (posted : (History.check g q').2 ≠ []) (valid : Http.Cpu.PositiveReads cs)
    (failed : Rejection historyCheck s j m turn prior g q' cs)
    (error : right <+: [0x12,0,0,0,0])
    (normal : left ≠ [] → [0x11] <+: left) : RepliesAgree r k n s j m := by
  by_cases empty : left = []
  · subst left
    exact shared.compatible (.inl List.nil_prefix)
  by_cases silent : right = []
  · subst right
    exact shared.compatible (.inr List.nil_prefix)
  rcases refusedPair aligned same accepted posted valid failed with
    clock | ⟨failure, raw, batch, cross⟩
  · exact .inr (.inr (.inr (.inl
      (shared.flip.clock error silent (normal empty) clock accepted.passed))))
  obtain ⟨first, second⟩ := reachedPair aligned accepted posted batch cross
  rw [← raw] at second
  obtain ⟨replies, length, good, encoded⟩ := shared.frames
  subst turn
  subst prior
  obtain ⟨x, y, hit, hit', equal, lt, reject, pass⟩ :=
    pair replies failure success second first same.symm raw cross.lt
  have history : replyHistoryFailure s j m r k n :=
    ⟨replies, right, x, y, (Decode.fn (Http.response bs)).2.length,
      good, hit, hit', equal, lt, List.length_pos_iff.mpr cross.2.1, reject, pass,
      silent, error, shared.second, shared.tag (normal empty)⟩
  exact .inr (.inr (.inr (.inr (.inr history))))

end Harness.Proofs.ProcessServiceCompare
