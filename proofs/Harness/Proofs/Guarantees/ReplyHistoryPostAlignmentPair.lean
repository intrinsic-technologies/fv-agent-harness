import Harness.Proofs.Guarantees.ReplyHistoryPostAlignmentSpec

set_option autoImplicit false
namespace Harness.Proofs.ReplyHistory.Align

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf

theorem atReply {check : RoomCheck} {r : KernelRun} {k n : Nat} {prior : Bytes}
    {h : History.State} {q : Bytes} {bs : List Bytes} {accepted : Bool}
    (replies : List Bytes)
    (measured : Measured check r k n replies.length prior h q bs accepted)
    (reached : Reached (History.check h q).1 (Http.response bs)) :
    ∃ x, (tlsAttempts r k n)[replies.length]? = some x ∧ x.reads.reverse = bs ∧
      x.body = (History.check h q).2 ∧
      check r k n prior x (Decode.fn (Http.response bs)).2.length accepted := by
  obtain ⟨x,atIndex,reads,body,test⟩ := measured
  exact ⟨x,atIndex,reads,body,test reached⟩

theorem pair {check : RoomCheck} : Pair check := by
  intro r s k n j m prior h g q q2 bs cs replies first second a b same raw lt
  obtain ⟨x,hx,rx,bodyX,fail⟩ := atReply replies first a
  obtain ⟨y,hy,ry,bodyY,pass⟩ := atReply replies second b
  rw [raw] at fail
  refine ⟨x,y,hx,hy,?_,?_,fail,pass⟩
  · rw [rx,ry]
    exact same
  · rw [bodyX,bodyY]
    exact lt

end Harness.Proofs.ReplyHistory.Align
