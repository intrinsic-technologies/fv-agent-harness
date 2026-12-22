import Harness.Proofs.Guarantees.HttpRoutePhysical
import Harness.Proofs.Guarantees.OnlineHistoryDriver
import Harness.Proofs.Guarantees.ReplyHistoryBlocks
import Harness.Proofs.Guarantees.AuthorizeJournal
import Harness.Proofs.HighMainRejectJournalSpec
import Harness.Proofs.AppWalkRoute

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ServiceObservable.HttpRoute

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open OnlineHistory
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem postOfRun (physical : PhysicalRun) (test : AppWalk.TestPath)
    (ordinary : OnlineHistory.Ordinary) (reject : HighMain.JournalRejected) (taken : TakenQuiet)
    (failed : ∀ pre : List Bytes, Http.Cpu.AllBlocksUsed (pre ++ [[]]) →
      Http.response (pre ++ [[]]) = [] ∧ Http.response pre = []) : PhysicalPost := by
  intro r k n key run keyed m root caller s loop wire earlier _ _ call ready fresh
  obtain ⟨l,x,lo,hi,record,tick,body,order,stop⟩ := physical run keyed call ready fresh
  rcases stop with ⟨cut,_⟩ | ⟨y,u,raw,_,calls,link,back,parsed⟩
  · exact ⟨l,x,lo,hi,record,tick,body,order,.inl cut⟩
  obtain ⟨z,start,rest⟩ := ready
  obtain ⟨_,here,_,_⟩ := AppWalk.resumeFrame call back.toPostBack
  obtain ⟨v,path,regs⟩ := test here
  have safe : JournalTarget v.RIP := by
    rw [path.ip]
    split <;> decide
  rcases ordinary run link path.walk safe with quiet | ⟨j,le,last,same,quiet⟩
  · exact ⟨n,x,Nat.le_trans lo hi,Nat.le_refl _,quiet.trans record,tick,body,order,.inl rfl⟩
  have bound : j ≤ n := Nat.le_of_add_le_add_left last.bound
  have result := AppWalk.resumeResult call back.toPostBack path.forget regs
  split at result
  · rw [← keyed] at result
    have silent := (reject run last.bound last.toBoundary result).1
    exact ⟨n,x,Nat.le_trans lo hi,Nat.le_refl _,(silent.same bound).trans (quiet.trans record),
      tick,body,order,.inl rfl⟩
  · rename_i valid
    have resume := AppWalk.restingAfterReach rest back valid last.reach path.mem
    have eq := ((parsed.outcome failed).success valid).2.1
    have unchanged := OnlineHistory.noRead taken run start lo hi calls.noRead
    refine ⟨j,x,Nat.le_trans lo le,bound,quiet.trans record,tick,body,order,
      .inr ⟨v,⟨y,last,resume⟩,?_,?_,same.trans unchanged⟩⟩
    · rw [← eq]
      exact result
    · rw [← eq]
      exact valid

end Harness.Proofs.ServiceObservable.HttpRoute
