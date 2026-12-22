import Harness.Proofs.Guarantees.ReplyHistoryWrite
import Harness.Proofs.Guarantees.ReplyHistoryPostBranch
import Harness.Proofs.Guarantees.ReplyHistoryRefill

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ReplyHistory

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open ServiceObservable.OnlineHistory (SentQuiet TakenQuiet Link)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

private theorem convertResponse (normal : History.Machine.HighDeliver)
    (located : History.Machine.HighDeliverLocated)
    {root s a : Slot.CPU} {key : Option Bytes} {h : History.State} {q raw : Bytes}
    (loaded : Decode.Loaded root.external) (admitted : (History.check h q).2 ≠ [])
    (call : Code.HistoryCall .receive root s a 0x2bc7 0x4aff key (History.check h q).1 raw) :
    let v := History.reply Decode.fn (History.check h q).1 raw
    ∃ b, History.Machine.Body .receive a b v ∧ CertWalk a b ∧
      (Reached (History.check h q).1 raw →
        History.Machine.RoomTest a b (History.check h q).2.length
          (Decode.fn raw).2.length (!v.2.isEmpty)) := by
  have site := call.site History.Machine.Delivery.found
  by_cases reached : Reached (History.check h q).1 raw
  · obtain ⟨b,result,path,room⟩ := located (h := h) (q := q) site call.args (call.loaded loaded)
      call.sentinel call.invoked.frame.bank.top admitted reached
    exact ⟨b,result,path,fun _ => room⟩
  · obtain ⟨b,result,path⟩ := normal site call.args (call.loaded loaded)
      call.sentinel call.invoked.frame.bank.top
    exact ⟨b,result,path,fun hit => False.elim (reached hit)⟩

theorem delivery (walk : HighMain.JournalWalk) (step : HighMain.JournalStep)
    (sent : SentQuiet) (taken : TakenQuiet) (invoke : HighMain.ReplyCall)
    (result : HighMain.ReplyResult) (finish : HighMain.ReplyFinish)
    (normal : History.Machine.HighDeliver) (located : History.Machine.HighDeliverLocated)
    (writer : HighMain.ReplyWriteJournal) (reject : HighMain.JournalRejected)
    (cleanup : HighMain.JournalCleanup) : Delivery historyCheck := by
  intro r k n i l j root v loop q raw x z h supply loaded later link rest response
  obtain ⟨a,start,call⟩ := invoke response
  obtain ⟨b,body,inside,room⟩ := convertResponse normal located (h := loop.history) (q := q)
    loaded h.tried.admitted call
  let answer := History.reply Decode.fn (History.check loop.history q).1 raw
  obtain ⟨last,len,c,d,u,test,flags,branch,dest,tail,stable,outcome⟩ :=
    result (v := answer) response call body
  have safe : JournalTarget u.RIP := by
    split at outcome
    · obtain ⟨_,_,here,_⟩ := outcome
      rw [here.ip]
      decide
    · rw [outcome.1.ip]
      decide
  have p : Passage r k n l j v :=
    ⟨Nat.le_of_lt later,link.bound,link.toBoundary,link.quiet,link.calls⟩
  rcases lengthTest (batch := answer.2) h.run walk step p later response.here.ip start
      inside room last.ip len test flags.ip branch dest.ip tail safe with cut |
      ⟨m,jm,now,measured⟩
  · exact h.cut sent taken cut
  have both := pipes sent taken h.run h.user now.le (Nat.le_of_add_le_add_left now.bound)
    (.ofLive now.calls)
  have prior := both.1.trans h.prior
  split at outcome
  · rename_i empty
    rw [empty] at measured
    exact h.reject reject now outcome prior empty measured
  rename_i nonempty
  obtain ⟨here,out,ptr,size,bound,data⟩ := outcome
  have keep : answer.2.isEmpty = false :=
    Bool.eq_false_iff.mpr fun bad => nonempty (List.isEmpty_iff.mp bad)
  rw [keep] at measured
  have live : Link r k n m z u :=
    ⟨now.visit,link.reach,now.bound,fun _ lo hi => by omega,.empty⟩
  exact h.write walk finish cleanup writer sent taken supply loaded live
    (stable.rest rest) out here ptr size bound data rfl nonempty measured now.le
    now.quiet prior both.2

end Harness.Proofs.ReplyHistory
