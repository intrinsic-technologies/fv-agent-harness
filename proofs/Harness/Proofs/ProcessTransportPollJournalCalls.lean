import Harness.Proofs.ProcessTransportPollJournalBody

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

theorem JournalExecution.onlineCall (e : JournalExecution r k t) (tail : JournalTailCall r k t cfg) :
    JournalOnlineCall r k t cfg := by
  intro origin n d j s vs z params h frame access route socket peer online limit safe target
  have start : Snapshot s cfg z :=
    ⟨access,route,h.reach,socket,.inr online,peer.size,fun _ => ⟨params,peer⟩⟩
  rcases e.finish tail h frame start limit safe target with done | ⟨m,u,w,lt,last,post,_,quiet⟩
  · exact .inl done
  · exact .inr ⟨m,u,w,lt,last,post online,quiet⟩

theorem JournalExecution.openingCall (e : JournalExecution r k t) (tail : JournalTailCall r k t cfg) :
    JournalOpeningCall r k t cfg := by
  intro origin n d s vs z h frame access route socket syn size
  have start : Snapshot s cfg z :=
    ⟨access,route,h.reach,socket,.inl syn,size,by simp [syn]⟩
  rcases e.finish tail h frame start (by decide) (by decide) (by decide) with done |
      ⟨m,u,w,lt,last,_,post,quiet⟩
  · exact .inl done
  · exact .inr ⟨m,u,w,lt,last,post syn rfl,quiet⟩

theorem journalCallsOfTail (p : Horizon r k t) (run : Simulates r k t) (view : ViewAt r k t)
    (dispatch : Dispatches r k t) (send : JournalSendSegment) (tail : JournalTailCall r k t cfg) :
    JournalOpeningCall r k t cfg ∧ JournalOnlineCall r k t cfg := by
  have e : JournalExecution r k t := ⟨p,run,view,dispatch,send⟩
  exact ⟨e.openingCall tail,e.onlineCall tail⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
