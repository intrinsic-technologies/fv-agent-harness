import Harness.Proofs.ProcessTransportPushCycle
import Harness.Proofs.ProcessTransportPushResume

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

variable {j : Nat}

theorem Linked.pushSend (h : Linked r k n t cfg z s)
    (p : Horizon r k t) (run : Simulates r k t) (view : ViewAt r k t)
    (dispatch : Dispatches r k t) (ret : SendReturns r t)
    (q : Push.Sending root s cfg old z params d (pcAt j :: vs))
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j)) :
    WireFromTls r t ∨ ∃ m u, n < m ∧ InsideBio r (k+n) (k+m) ∧
      ((Linked r k m t cfg z u ∧ Push.Online root u j vs cfg old z) ∨
       (Linked r k m t cfg (advance cfg z params) u ∧
        Push.Head root u cfg old (advance cfg z params) params d (pcAt j :: vs))) := by
  obtain ⟨a,call,access,route,_,_,args,fields,seg⟩ :=
    pushCall q.frame q.ctx.access q.ctx.route q.ctx.socket q.ctx.peer h.reach q.ctx.online
      q.regs q.positive
  rcases h.stepBio p run call.cert with done | ⟨i,lt,atCall,before⟩
  · exact .inl done
  rcases atCall.sendSegment (d := d) p run view dispatch ret call.frame access route
      fields args seg with done | ⟨l,b,ok,more,atReply,gap,ans⟩
  · exact .inl done
  cases ok with
  | false =>
    obtain ⟨u,path,result⟩ := q.failure call h.reach ans limit safe
    rcases atReply.walkBio p run path with done | ⟨m,le,last,after⟩
    · exact .inl done
    exact .inr ⟨m,u,by omega,(before.join gap).join after,.inl ⟨last,result⟩⟩
  | true =>
    obtain ⟨w,path,qw⟩ := q.success call h.reach ans
    rcases atReply.walkBio p run path with done | ⟨e,le,atTimer,after⟩
    · exact .inl done
    change Linked r k e t cfg (advance cfg z params) w at atTimer
    rcases atTimer.pushTimer p run view dispatch qw with done | ⟨m,u,em,last,quiet,result⟩
    · exact .inl done
    exact .inr ⟨m,u,by omega,((before.join gap).join after).join quiet,.inr ⟨last,result⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
