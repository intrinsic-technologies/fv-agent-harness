import Harness.Proofs.ProcessWorkRunStart
import Harness.Proofs.ProcessResultsRunGuardSpec
import Harness.Proofs.ProcessResultWaitPartial

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace Harness.Proofs.ProcessWorkRun
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessResults
open JobChannel.HTTPS.Agent.ProcessResults.Run
  (PumpSession PartialPump PartialWait GuardedTails)
open JobChannel.Harness Harness.Spec.Runtime Harness.Spec.Headline
open ToolsShared Harness.Proofs.ProcessDisclosure
open Kernel.Spec.Guarantees.ProcessView hiding Frame Word image
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t : CPU} {a : Tools.Action} {f : Frame} {r : KernelRun}
  {k n i j : Nat} {live : Live} {stop : Prop}

theorem finish (session : PumpSession r k n i f a live stop) (entry : Entry s f a)
    (tool : a.tool = .run) (drain : PartialPump r k n) (wait : PartialWait r k n)
    (tails : GuardedTails) (start : ProcessResults.Run.Started r k n a s live j t) :
    stop ∨ ∃ es l u result, j ≤ l ∧ live es l u ∧ Output s u result := by
  cases start with
  | pipe now parent _ _ bad code zero =>
    obtain ⟨u,path,out⟩ := tails.pipe entry parent code bad zero
    rcases session.route now path with cut | ⟨l,le,done⟩
    · exact .inl cut
    exact .inr ⟨_,l,u,_,le,done,out⟩
  | fork now parent _ _ code =>
    obtain ⟨u,path,out⟩ := tails.fork entry parent code
    rcases session.route now path with cut | ⟨l,le,done⟩
    · exact .inl cut
    exact .inr ⟨_,l,u,_,le,done,out⟩
  | parent now parent opened code fd =>
    rcases drain session tool entry now parent opened code fd with
      cut | ⟨reads,close,all,eof,m,le,held,p,win,data,id,count,buf⟩
    · exact .inl cut
    have short : (all.take ResultIO.captureLimit).length ≤ ResultIO.captureLimit := by
      rw [List.length_take]; omega
    rcases wait session entry held p opened.positive id short count buf with
      cut | ⟨retries,w,v,bound,there,ready,_,_,final,_,value,pid,_,size,bytes⟩
    · exact .inl cut
    obtain ⟨u,path,out⟩ := tails.wait entry ready value final pid opened.positive size short bytes
    rcases session.route there path with cut | ⟨l,above,done⟩
    · exact .inl cut
    exact .inr ⟨_,l,u,_,by omega,done,out⟩

theorem guardedRun (opening : Opening r k n i f a s live stop)
    (session : PumpSession r k n i f a live stop)
    (files : Files.History large r.state k (k+n)) (allocate : Capture.Allocate r k n)
    (drain : PartialPump r k n) (wait : PartialWait r k n) (tails : GuardedTails)
    (tool : a.tool = .run) (now : live [] j s) (entry : Entry s f a) :
    stop ∨ ∃ es l u result, j ≤ l ∧ live es l u ∧ Output s u result := by
  rcases partialStart opening files allocate tool now entry with cut | ⟨m,t,le,started⟩
  · exact .inl cut
  rcases finish session entry tool drain wait tails started with cut | ⟨es,l,u,result,bound,done,out⟩
  · exact .inl cut
  exact .inr ⟨es,l,u,result,Nat.le_trans le bound,done,out⟩

end Harness.Proofs.ProcessWorkRun
