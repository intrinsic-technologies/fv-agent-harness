import Harness.Proofs.Guarantees.ReplyHistoryWriters

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ReplyHistory.Returned

open Harness.Spec.Headline
open Harness.Proofs.Headline.Transport (Socket)
open JobChannel (Bytes)
open JobChannel.Harness (Frame)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open ServiceObservable (JournalQuiet)
open ServiceObservable.OnlineHistory (SentQuiet TakenQuiet Link noRead)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n i l m : Nat} {loop after : Main.Loop} {q raw body : Bytes}
  {x : TlsExchange} {s root : Slot.CPU} {z : Socket}

private theorem afterWrite (h : Returned r k n i l loop q raw x)
    (walk : HighMain.JournalWalk) (finish : HighMain.ReplyFinish)
    (cleanup : HighMain.JournalCleanup) (sent : SentQuiet) (taken : TakenQuiet)
    (supply : Code.Supplies root) (loaded : Decode.Loaded root.external)
    (link : Link r k n m z s) (rest : AppWalk.Resting r k z s)
    (done : Code.Output root s (Main.bootKey r k) after) (site : Http.Cpu.At s 0x4b9d)
    (lo : l ≤ m) (tried : Tried r k i m loop.history q x)
    (written : Pipes.sent r k m .reply = Pipes.sent r k i .reply ++ (Frame.reply body).bytes)
    (reply : Accepted r k n (Pipes.sent r k i .reply) loop.history q x.reads.reverse after.history body)
    (seen : Observation historyCheck r k n i loop.history q x true) :
    Turn historyCheck r k n (HeaderAt r k n) i loop.history := by
  have hi := Nat.le_of_add_le_add_left link.bound
  have endAt : JournalQuiet r (k+m) (k+n) →
      Pipes.sent r k n .reply = Pipes.sent r k m .reply →
      Turn historyCheck r k n (HeaderAt r k n) i loop.history := by
    intro quiet same
    exact .writing tried hi (quiet.same hi) reply seen (same.trans written) List.prefix_rfl
  obtain ⟨v,path,stable,next⟩ := finish done site
  have safe : JournalTarget v.RIP := by
    split at next
    · rw [next.here.ip]; decide
    · rw [next.2.top.ip]; decide
  rcases walk h.run link.bound link.toBoundary path safe with ⟨quiet,calls⟩ |
      ⟨j,mj,bound,visit,quiet,calls,_,_⟩
  · exact endAt quiet
      (pipes sent taken h.run link.user hi (Nat.le_refl _) (.ofLive calls)).1
  have jn := Nat.le_of_add_le_add_left bound
  have both := pipes sent taken h.run link.user mj jn (.ofLive calls)
  have exit : ∀ rc, Code.Cleaning root v rc →
      Turn historyCheck r k n (HeaderAt r k n) i loop.history := by
    intro rc cleaning
    obtain ⟨silent,same⟩ := cleanup h.run bound visit cleaning
    rw [Nat.add_sub_cancel_left] at same
    exact endAt (quiet.join silent) (same.trans both.1)
  split at next
  · exact exit 0 next
  have il := h.earlier
  have final : Tried r k i j loop.history q x :=
    ⟨tried.admitted,tried.body,both.2.trans tried.request,(quiet.same mj).trans tried.attempts⟩
  exact .complete final (by omega) jn reply seen (both.1.trans written)
    ⟨root,v,after,⟨z,ServiceObservable.OnlineHistory.resume link bound visit,stable.rest rest⟩,
      supply,loaded,rfl,next⟩

theorem write (h : Returned r k n i l loop q raw x)
    (walk : HighMain.JournalWalk) (finish : HighMain.ReplyFinish)
    (cleanup : HighMain.JournalCleanup) (writer : HighMain.ReplyWriteJournal)
    (sent : SentQuiet) (taken : TakenQuiet)
    (supply : Code.Supplies root) (loaded : Decode.Loaded root.external)
    (link : Link r k n m z s) (rest : AppWalk.Resting r k z s)
    (out : Code.Output root s (Main.bootKey r k) after) (here : Http.Cpu.At s 0x4b16)
    (ptr : JobChannel.Gate.gpr s 8 = History.Machine.batchPtr)
    (len : (JobChannel.CoreTransfer.dword s 9).toNat = body.length)
    (size : body.length ≤ 0x100000) (data : JobChannel.CoreTransfer.Resident s.external History.Machine.batchPtr body)
    (convert : History.reply Decode.fn (History.check loop.history q).1 raw = (after.history,body))
    (valid : body ≠ [])
    (measured : Reached (History.check loop.history q).1 raw →
      Decision r (k+l-1) (k+m) (History.check loop.history q).2.length
        (Decode.fn raw).2.length true)
    (lo : l ≤ m) (prior : JournalQuiet r (k+l) (k+m))
    (same : Pipes.sent r k m .reply = Pipes.sent r k i .reply)
    (request : Pipes.taken r k m .request = Pipes.taken r k l .request) :
    Turn historyCheck r k n (HeaderAt r k n) i loop.history := by
  rcases writer h.run link.bound link.toBoundary out here ptr len size data valid with
      ⟨quiet,piece,written,short,receipt⟩ |
      ⟨j,v,mj,bound,visit,stable,done,site,quiet,none,written,head⟩
  · rw [Nat.add_sub_cancel_left,same] at written
    have whole := prior.join quiet
    by_cases empty : piece = []
    · rw [empty,List.append_nil] at written
      exact h.pending whole written
    obtain ⟨reply,seen⟩ := h.firstHeader convert valid measured lo (Nat.le_refl _)
      whole same (receipt empty)
    exact .writing h.tried h.bound (whole.same h.bound) reply seen written short
  have whole := prior.join quiet
  obtain ⟨reply,seen⟩ := h.firstHeader convert valid measured lo bound whole same head
  have held := noRead taken h.run link (Nat.le_of_lt mj) (Nat.le_of_add_le_add_left bound) none
  have lj : l ≤ j := by omega
  have final : Tried r k i j loop.history q x :=
    ⟨h.tried.admitted,h.tried.body,held.trans (request.trans h.tried.request),
      (whole.same lj).trans h.tried.attempts⟩
  rw [same] at written
  exact h.afterWrite walk finish cleanup sent taken supply loaded
    (ServiceObservable.OnlineHistory.resume link bound visit) (stable.rest rest) done site
    lj final written reply seen

end Harness.Proofs.ReplyHistory.Returned
