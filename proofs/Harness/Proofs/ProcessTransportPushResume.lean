import Harness.Proofs.ProcessTransportPushNext
import Harness.Proofs.ProcessTransportSend

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {d k n t : Nat} {s root : Slot.CPU} {vs : List CoreTransfer.Word}
  {cfg : FilterConfig} {old z : Socket} {params : Peer}

local notation "advance" => _root_.Harness.Proofs.Headline.Transport.push

theorem Linked.pushTimer (h : Linked r k n t cfg (advance cfg z params) s)
    (p : Horizon r k t) (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (q : Push.Published root s cfg old z params 0xd79 d vs) :
    WireFromTls r t ∨ ∃ m u, n ≤ m ∧ Linked r k m t cfg (advance cfg z params) u ∧
      InsideBio r (k+n) (k+m) ∧ Push.Head root u cfg old (advance cfg z params) params d vs := by
  rcases q.timer (physicalEnv r k t) with ⟨a,path,qa,regs⟩ | ⟨x,y,a,path,req,back⟩
  · obtain ⟨u,tail,result⟩ := qa.next regs
    rcases h.walkBio p run (path.join tail) with done | ⟨m,le,last,quiet⟩
    · exact .inl done
    exact .inr ⟨m,u,le,last,quiet,result⟩
  rcases h.walkBio p run (path.join req.cert) with done | ⟨i,le,atCall,before⟩
  · exact .inl done
  rcases atCall.clockBio p view dispatch req with done | ⟨l,b,value,lt,atReply,edge,reply,gap⟩
  · exact .inl done
  obtain ⟨w,walk,qw,regs⟩ := back b value edge reply
  obtain ⟨u,tail,result⟩ := qw.next regs
  rcases atReply.walkBio p run (walk.join tail) with done | ⟨m,more,last,after⟩
  · exact .inl done
  exact .inr ⟨m,u,by omega,last,(before.join gap).join after,result⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
