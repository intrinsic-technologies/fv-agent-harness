import Harness.Proofs.Guarantees.ReplyHistoryPostBranchSpec
import Harness.Proofs.Guarantees.ReplyHistoryRoute

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ReplyHistory

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open ServiceObservable.OnlineHistory (StartAtCuts GateAtCuts PhysicalRun SentQuiet TakenQuiet)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

structure Returned (r : KernelRun) (k n i l : Nat) (loop : Main.Loop)
    (q raw : Bytes) (x : TlsExchange) : Prop where
  run : HighMain.Run r k (k+n)
  user : Kernel.Spec.Guarantees.ProcessView.User r.state (k+l) 0
  earlier : i < l
  bound : l ≤ n
  started : k < x.tick
  tried : Tried r k i l loop.history q x
  before : Pipes.sent r k (x.tick-k) .reply = Pipes.sent r k i .reply
  prior : Pipes.sent r k l .reply = Pipes.sent r k i .reply
  post : PostOutcome r x (k+l-1) raw
  nonempty : raw ≠ []

def Delivery (check : RoomCheck) : Prop :=
  ∀ {r : KernelRun} {k n i l j : Nat} {root v : Slot.CPU}
    {loop : Main.Loop} {q raw : Bytes} {x : TlsExchange}
    {z : Harness.Proofs.Headline.Transport.Socket},
    Returned r k n i l loop q raw x → Code.Supplies root → Decode.Loaded root.external →
    l < j → JournalLinked (k+l) r k j (k+n) (AppWalk.config r k) z v →
    AppWalk.Resting r k z v → Code.Response root v (Main.bootKey r k)
      (loop.booked (History.check loop.history q).1 (History.check loop.history q).2) raw →
    Turn check r k n (HeaderAt r k n) i loop.history

theorem caller {check : RoomCheck} (splitPost : PostBranch check)
    (deliver : Delivery check) : Caller check := by
  intro r k n i l root origin s u loop q raw x z run supply loaded il started tried
    before prior ready posting link back post
  rcases splitPost (loop := loop) run supply loaded il started tried before prior ready posting
      link back post with done | ⟨j,v,later,live,rest,response,valid⟩
  · exact done
  have returned : Returned r k n i l loop q raw x :=
    ⟨run,link.user,il,Nat.le_of_add_le_add_left link.bound,started,tried,before,prior,post,valid⟩
  exact deliver returned supply loaded later live rest response

theorem histories (runs : Runs) (start : StartAtCuts) (reads : HighMain.ReadJournal)
    (gate : GateAtCuts) (post : PhysicalRun) (sent : SentQuiet) (taken : TakenQuiet)
    (failed : FailedRead) (splitPost : PostBranch historyCheck) (deliver : Delivery historyCheck) :
    LocatedHistories historyCheck :=
  compose historyCheck (stages runs start reads gate post sent taken failed (caller splitPost deliver))

end Harness.Proofs.ReplyHistory
