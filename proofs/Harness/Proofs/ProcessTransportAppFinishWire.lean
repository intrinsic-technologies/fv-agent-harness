import Harness.Proofs.ProcessTransportAppFinishRun
import Harness.Proofs.ProcessTransportAppFinishEdge
import Harness.Proofs.ProcessTransportConnectServicePaths
import Harness.Proofs.ProcessTransportConnectResolve
import Harness.Proofs.ProcessTransportPollCalls
import Harness.Proofs.ProcessTransportPollTailSpec

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n m t : Nat} {cfg : FilterConfig} {z : Socket}
    {s u v : Slot.CPU} {vs : List Word}

open Kernel.Spec.Execution
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

abbrev wireMode (r : KernelRun) (k t : Nat) (cfg : FilterConfig) : Mode where
  stack _ := True
  cut := WireFromTls r t
  visit n z s := Linked r k n t cfg z s
  active n z s := (∃ peer, Session r k n t cfg z peer s) ∧ QueueProof.Eligible r k n z s

theorem wireDriver (offline : OfflineCalls) (online : OnlineCalls)
    (clock : AppRead.AppClock) (replay : Poll.TailReplay)
    {ed : JobChannel.Controller.Edition}
    (pin : PinnedRun r ed) (p : Horizon r k t) (first : FirstUser r.state k)
    (view : ViewAt r k t) (lib : TlsLibraryContractAt r t) (key : Main.bootKey r k ≠ none)
    (forms : ExecutesForms r t) (dispatch : Dispatches r k t) (ret : SendReturns r t) :
    Driver (wireMode r k t cfg) cfg := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro n z s link
    change Linked r k n t cfg z s at link
    exact link.reach
  · rintro n z s ⟨⟨peer,sess⟩,_⟩
    exact waitOfNetwork sess.link.reach sess.online sess.network
  · intro n z s u link path diff
    exact Linked.servicePath link p view forms path.service diff
  · intro n z s u link _ path before same diff
    rcases AppSend.unsentWalk link p view forms path before with
      cut | ⟨m,le,last,quiet,stuck⟩
    · exact .inl cut
    have lt := Nat.lt_of_le_of_ne le (fun eq => diff (congrArg (·.RIP) (stuck eq)))
    refine .inr ⟨m,lt,last,?_⟩
    rintro ⟨⟨peer,sess⟩,ok⟩
    exact ⟨⟨peer,sess.preserve view last same⟩,ok.preserve le same quiet⟩
  · rintro n z s vs ⟨⟨peer,sess⟩,ok⟩ point _
    obtain ⟨x,call,edge⟩ := requestClock point
    rcases clock (d := 0) (j := 0x1840) sess.link p view forms point.toFrame call edge
        (by decide) (by decide) with cut | ⟨m,b,c,u,value,lt,last,quiet,_,_,_,ans⟩
    · exact .inl cut
    obtain ⟨pu,save,same⟩ := resumeClock (r := r) (k := k) (t := t) point ans
    exact .inr ⟨m,u,lt,last,⟨⟨peer,sess.preserve view last same⟩,
      ok.preserve (Nat.le_of_lt lt) same (quiet (by decide) (by decide))⟩,pu,save⟩
  · rintro n z s u v vs ⟨⟨peer,sess⟩,ok⟩ point entry _ _
    rcases AppSend.unsentWalk sess.link p view forms entry.path.clean
        (by rw [point.rip]; decide) with cut | ⟨i,li,prev,prior,_⟩
    · exact .inl cut
    rcases entry.cross p view forms prev with cut | ⟨j,lj,src,dst,step⟩
    · exact .inl cut
    obtain ⟨live,outer⟩ := entry.enter first key (by omega) src dst.toBoundary
    have session := sess.preserve view dst entry.preserve
    have eligible := ok.preserve (m := j+1) (by omega) entry.preserve (prior.join step)
    rcases online (n := j) pin p view lib forms ret session live outer eligible (fun ne => (ne rfl).elim)
        (entry.point.push entry.push).1.mapped with
      cut | ⟨m,y,q,w,lm,res,_,_,_,_,result,_⟩
    · exact .inl cut
    exact .inr ⟨m,y,w,by omega,res.link,waitOfNetwork res.link.reach res.online res.network,result⟩
  · intro n z s vs link point room wait _
    change Linked r k n t cfg z s at link
    have path := link.finishClosePath (d := 5) p view forms ret point (link.backed view) room wait
    have run : Simulates r k t := p.simulates view forms
    obtain ⟨opening,poll⟩ := Poll.callsOfTail p run view dispatch ret
      (replay (cfg := cfg) p run view dispatch ret)
    rcases path.resolve opening poll with
      cut | ⟨m,u,y,lt,last,conn,idle,_,_,pu,delta,flags,sp,kept⟩
    · exact .inl cut
    exact .inr ⟨m,y,u,lt,last,conn.socket,idle,pu,sp,delta,kept,flags⟩
  · intro n z s u v vs call back f link entry safe _
    rcases Linked.serviceWalk link p view forms entry.path.walk with
      cut | ⟨i,li,prev,_⟩
    · exact .inl cut
    rcases entry.cross p view forms prev with cut | ⟨j,lj,src,dst,_⟩
    · exact .inl cut
    obtain ⟨live,outer⟩ := entry.enter first key (by omega) src dst.toBoundary
    rcases offline (n := j) pin p view lib forms dst live outer safe with
      cut | ⟨m,w,lt,last,same,_,res⟩
    · exact .inl cut
    exact .inr ⟨m,w,by omega,last,same,res⟩

theorem walk (offline : OfflineCalls) (online : OnlineCalls) (clock : AppRead.AppClock)
    (replay : Poll.TailReplay) : Walk := by
  intro r ed k n t cfg z s pin p first view lib key forms dispatch ret link point room verified live
  have d := wireDriver (cfg := cfg) offline online clock replay pin p first view lib key
    forms dispatch ret
  exact d.finish (n := n) (z := z) link point room verified live True.intro

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
