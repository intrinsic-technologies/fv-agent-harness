import Harness.Proofs.ProcessTransportPollBody

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat} {cfg : FilterConfig}

theorem Execution.onlineCall (e : Execution r k t) (tail : TailCall r k t cfg) :
    OnlineCall r k t cfg := by
  intro n d j s vs z params h frame access route socket peer online limit safe
  have start : Snapshot s cfg z :=
    ⟨access,route,h.reach,socket,.inr online,peer.size,fun _ => ⟨params,peer⟩⟩
  rcases e.finish tail h frame start limit safe with done | ⟨m,u,w,lt,last,post,_,quiet⟩
  · exact .inl done
  · exact .inr ⟨m,u,w,lt,last,post online,quiet⟩

theorem Execution.openingCall (e : Execution r k t) (tail : TailCall r k t cfg) :
    OpeningCall r k t cfg := by
  intro n d s vs z h frame access route socket syn size
  have start : Snapshot s cfg z :=
    ⟨access,route,h.reach,socket,.inl syn,size,by simp [syn]⟩
  rcases e.finish tail h frame start (by decide) (by decide) with done |
      ⟨m,u,w,lt,last,_,post,quiet⟩
  · exact .inl done
  · exact .inr ⟨m,u,w,lt,last,post syn rfl,quiet.toNoSend⟩

theorem callsOfTail (p : Horizon r k t) (run : Simulates r k t) (view : ViewAt r k t)
    (dispatch : Dispatches r k t) (ret : SendReturns r t) (tail : TailCall r k t cfg) :
    OpeningCall r k t cfg ∧ OnlineCall r k t cfg := by
  have e : Execution r k t := ⟨p,run,view,dispatch,ret⟩
  exact ⟨e.openingCall tail,e.onlineCall tail⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
