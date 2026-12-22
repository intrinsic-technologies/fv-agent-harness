import Harness.Proofs.Guarantees.ReplyHistoryPostTest
import Harness.Proofs.Guarantees.ReplyHistoryPostRefusal
import Harness.Proofs.Guarantees.OnlineHistoryDriver
import Harness.Proofs.AppWalkRoute

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ReplyHistory

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open ServiceObservable (JournalQuiet)
open ServiceObservable.OnlineHistory (SentQuiet noWrite)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

namespace PostBranch

variable {r : KernelRun} {k n i l : Nat} {u : Slot.CPU}
  {z : Harness.Proofs.Headline.Transport.Socket}

theorem cut {check : RoomCheck} {h : History.State} {q : Bytes} {x : TlsExchange}
    (sent : SentQuiet) (run : HighMain.Run r k (k+n))
    (link : JournalLinked (k+l) r k l (k+n) (AppWalk.config r k) z u)
    (tried : Tried r k i l h q x) (prior : Pipes.sent r k l .reply = Pipes.sent r k i .reply)
    (quiet : JournalQuiet r (k+l) (k+n)) (calls : PostCalls r (k+l) (k+n)) :
    Turn check r k n (HeaderAt r k n) i h := by
  have le := Nat.le_of_add_le_add_left link.bound
  have posts := (quiet.same le).trans tried.attempts
  exact .pending ⟨[x],posts.symm⟩
    ((noWrite sent run link le (Nat.le_refl n) calls).trans prior)

end PostBranch

theorem postBranch (check : RoomCheck) (step : HighMain.JournalStep)
    (reject : HighMain.JournalRejected) (sent : SentQuiet) : PostBranch check := by
  intro r k n i l root origin s u loop q raw x z run _ _ _ started tried before prior ready call
    link back post
  obtain ⟨_,here,_,_⟩ := AppWalk.resumeFrame call back.toPostBack
  obtain ⟨a,v,test,atBranch,jump,path,registers⟩ := AppWalk.postTest here
  rcases step run link.bound link.toBoundary test (by rw [atBranch.ip]; decide) with
    ⟨quiet,calls⟩ | ⟨m,lm,limit,visit,first,firstCalls,_,_⟩
  · exact .inl (PostBranch.cut sent run link tried prior quiet calls)
  have target : JournalTarget v.RIP := by rw [path.ip]; split <;> decide
  rcases step run limit visit jump target with
    ⟨quiet,calls⟩ | ⟨j,mj,hi,atEnd,second,secondCalls,arrival,source⟩
  · exact .inl (PostBranch.cut sent run link tried prior
      (first.join quiet) (firstCalls.append calls))
  have later := Nat.lt_trans lm mj
  have quiet := first.join second
  have calls := firstCalls.append secondCalls
  have result := AppWalk.resumeResult call back.toPostBack path.forget registers
  split at result
  · rename_i empty
    subst raw
    have failed := result
    obtain ⟨_,_,site,_⟩ := result
    have same := noWrite sent run link (Nat.le_of_lt later)
      (Nat.le_of_add_le_add_left hi) calls
    exact .inl (PostBranch.refused reject run started tried before post later hi atEnd failed
      (source.trans atBranch.ip) (arrival ServiceSite.postFailure site.ip) quiet (same.trans prior))
  · rename_i valid
    obtain ⟨_,_,rest⟩ := ready
    exact .inr ⟨j,v,later,⟨atEnd,link.reach,hi,quiet,calls⟩,
      AppWalk.restingAfterReach rest back valid link.reach path.mem,result,valid⟩

end Harness.Proofs.ReplyHistory
