import Harness.Proofs.Guarantees.ReplyHistoryPostBranchSpec
import Harness.Proofs.Guarantees.ReplyHistoryPostAlignmentSingle
import Harness.Proofs.Guarantees.AuthorizeJournal
import Harness.Proofs.HighMainRejectJournalSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ReplyHistory.PostBranch

open Harness.Spec.Headline Harness.Spec.ServiceSlot
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open ServiceObservable (JournalQuiet)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {check : RoomCheck} {r : KernelRun} {k n i j l : Nat} {h : History.State}
  {q : Bytes} {x : TlsExchange}

private theorem quietFromReturn {d e : Nat} (arrival : serviceArrival r d ServiceSite.postResume = true)
    (tail : JournalQuiet r (d+1) e) : Quiet r d e := by
  have rip := (ServiceObservable.arrival_iff.mp arrival).2.2
  apply Quiet.join (j := d+1)
  · apply Quiet.step <;> rw [rip] <;> decide
  · intro u lo hi
    exact ⟨(tail u lo hi).read,(tail u lo hi).post⟩

private theorem atTurn (tried : Tried r k i l h q x)
    (last : tlsAttempts r k n = tlsAttempts r k l)
    (reason : Rejection check r k n (tlsAttempts r k i).length (Pipes.sent r k i .reply)
      h q x.reads.reverse) : ErrorCause check r k n i h q x := by
  rcases reason with clock | empty | ⟨failed,y,atY,_,_,test⟩
  · exact .inl clock
  · exact .inr (.inl empty)
  have atX := tried.aligned (n := n) (by rw [last]; exact List.prefix_rfl)
  have same : x = y := Option.some.inj (atX.symm.trans atY)
  subst y
  exact .inr (.inr ⟨failed,test⟩)

theorem refused {root v : Slot.CPU}
    (reject : HighMain.JournalRejected) (run : HighMain.Run r k (k+n))
    (started : k < x.tick) (tried : Tried r k i l h q x)
    (before : Pipes.sent r k (x.tick-k) .reply = Pipes.sent r k i .reply)
    (post : PostOutcome r x (k+l-1) [])
    (later : l < j) (limit : k+j ≤ k+n) (visit : Boundary r (k+j) v)
    (error : Code.Rejected root v (Main.bootKey r k))
    (branch : (r.state (k+j-1)).cpu.RIP = pcAt ServiceSite.postBranch)
    (failed : serviceArrival r (k+j-1) ServiceSite.postFailure = true)
    (quiet : JournalQuiet r (k+l) (k+j))
    (prior : Pipes.sent r k j .reply = Pipes.sent r k i .reply) :
    Turn check r k n (HeaderAt r k n) i h := by
  obtain ⟨tail,stop⟩ := reject run limit visit error
  rw [Nat.add_sub_cancel_left] at stop
  have whole := quiet.join tail
  have bound : l ≤ n := by omega
  have last := whole.same bound
  rcases stop with silent | ⟨⟨e,lo,hi,call,arrival,unchanged⟩,out,sent,piece⟩
  · exact .pending ⟨[x],(last.trans tried.attempts).symm⟩ (silent.trans prior)
  have order := post.order
  have clear : Quiet r (k+l-1) e := by
    apply quietFromReturn post.post
    exact whole.restrict (by omega) (Nat.le_of_lt hi)
  rw [prior] at sent
  refine .error tried bound last post.valid (atTurn tried last ?_) sent piece
  exact post.refusal (f := k+j-1) (e := e) started (by omega) (by omega) hi branch failed call arrival clear
    before (unchanged.trans prior)

end Harness.Proofs.ReplyHistory.PostBranch
