import Harness.Proofs.Guarantees.ReplyHistoryLength

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ReplyHistory

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.Harness (Frame)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open ServiceObservable (JournalQuiet)
open ServiceObservable.OnlineHistory (SentQuiet TakenQuiet)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n i l m stop : Nat} {loop : Main.Loop} {q raw body : Bytes}
  {x : TlsExchange} {next : History.State} {s root : Slot.CPU}

namespace Returned

theorem pending (h : Returned r k n i l loop q raw x)
    (quiet : JournalQuiet r (k+l) (k+n))
    (same : Pipes.sent r k n .reply = Pipes.sent r k i .reply) :
    Turn historyCheck r k n (HeaderAt r k n) i loop.history :=
  .pending ⟨[x],((quiet.same h.bound).trans h.tried.attempts).symm⟩ same

theorem cut (h : Returned r k n i l loop q raw x)
    (sent : SentQuiet) (taken : TakenQuiet) (endAt : JournalCut r (k+l) (k+n)) :
    Turn historyCheck r k n (HeaderAt r k n) i loop.history := by
  have same := pipes sent taken h.run h.user h.bound (Nat.le_refl _) (.ofLive endAt.2)
  exact h.pending endAt.1 (same.1.trans h.prior)

theorem reject (h : Returned r k n i l loop q raw x)
    (finish : HighMain.JournalRejected) (p : Passage r k n l m s)
    (error : Code.Rejected root s (Main.bootKey r k))
    (same : Pipes.sent r k m .reply = Pipes.sent r k i .reply)
    (empty : (History.reply Decode.fn (History.check loop.history q).1 raw).2 = [])
    (measured : Reached (History.check loop.history q).1 raw →
      Decision r (k+l-1) (k+m) (History.check loop.history q).2.length
        (Decode.fn raw).2.length false) :
    Turn historyCheck r k n (HeaderAt r k n) i loop.history := by
  obtain ⟨quiet,endAt⟩ := finish h.run p.bound p.visit error
  rw [Nat.add_sub_cancel_left] at endAt
  have whole := p.quiet.join quiet
  rcases endAt with silent | ⟨⟨f,lo,hi,call,arrival,prior⟩,out,written,piece⟩
  · exact h.pending whole (silent.trans same)
  rw [same] at written
  refine .error h.tried h.bound (whole.same h.bound) h.post.valid
    (.inr (.inr ⟨?_,?_⟩)) written piece
  · rw [← (h.post.success h.nonempty).2.1]
    exact empty
  · exact h.observe measured lo hi ⟨call,arrival⟩
      (whole.restrict (Nat.le_refl _) (Nat.le_of_lt hi)) (prior.trans same)

theorem firstHeader (h : Returned r k n i l loop q raw x)
    (convert : History.reply Decode.fn (History.check loop.history q).1 raw = (next,body))
    (valid : body ≠ [])
    (measured : Reached (History.check loop.history q).1 raw →
      Decision r (k+l-1) (k+m) (History.check loop.history q).2.length
        (Decode.fn raw).2.length true)
    (before : l ≤ m) (bound : stop ≤ k+n)
    (quiet : JournalQuiet r (k+l) stop)
    (same : Pipes.sent r k m .reply = Pipes.sent r k i .reply)
    (head : HighMain.HeaderArrival r k m stop) :
    Accepted r k n (Pipes.sent r k i .reply) loop.history q x.reads.reverse next body ∧
    Observation historyCheck r k n i loop.history q x true := by
  obtain ⟨f,lo,hi,arrive,prior⟩ := head
  have clear := quiet.restrict (Nat.le_refl _) (Nat.le_of_lt hi)
  exact ⟨h.accepted (f := f) convert valid (by omega) (by omega) arrive clear (prior.trans same),
    h.observe measured lo (by omega) arrive clear (prior.trans same)⟩

end Returned
end Harness.Proofs.ReplyHistory
