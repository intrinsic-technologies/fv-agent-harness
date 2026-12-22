import Harness.Proofs.Guarantees.ReplyHistoryPhysical

set_option autoImplicit false
namespace Harness.Proofs.ReplyHistory

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def PostBranch (check : RoomCheck) : Prop :=
  ∀ {r : KernelRun} {k n i l : Nat} {root origin s u : Slot.CPU}
    {loop : Main.Loop} {q raw : Bytes} {x : TlsExchange}
    {z : Harness.Proofs.Headline.Transport.Socket},
    HighMain.Run r k (k+n) → Code.Supplies root → Decode.Loaded root.external →
    i < l → k < x.tick → Tried r k i l loop.history q x →
    Pipes.sent r k (x.tick-k) .reply = Pipes.sent r k i .reply →
    Pipes.sent r k l .reply = Pipes.sent r k i .reply →
    ServiceObservable.HttpRoute.Ready r k n (x.tick-k) s →
    Code.Posting root origin s (Main.bootKey r k)
      (loop.booked (History.check loop.history q).1 (History.check loop.history q).2)
      (History.check loop.history q).2 →
    JournalLinked (k+l) r k l (k+n) (AppWalk.config r k) z u →
    AppWalk.PostReturn s u z raw → PostOutcome r x (k+l-1) raw →
    Turn check r k n (HeaderAt r k n) i loop.history ∨
      ∃ j v, l < j ∧ JournalLinked (k+l) r k j (k+n) (AppWalk.config r k) z v ∧
        AppWalk.Resting r k z v ∧
        Code.Response root v (Main.bootKey r k)
          (loop.booked (History.check loop.history q).1 (History.check loop.history q).2) raw ∧
        raw ≠ []

end Harness.Proofs.ReplyHistory
