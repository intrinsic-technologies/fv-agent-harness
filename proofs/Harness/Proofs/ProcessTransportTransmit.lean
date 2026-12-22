import Harness.Proofs.ProcessTransportPhysical

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {d k n t : Nat} {s root : Slot.CPU} {vs : List CoreTransfer.Word}
  {cfg : FilterConfig} {z : Socket} {f : ByteArray}

variable {act : _root_.Harness.Proofs.Headline.Transport.Action}

theorem Linked.sendAttempt (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (ret : SendReturns r t) (seg : Segment cfg z act f)
    (q : TxFrame root s 0x6e4 d vs f) (v : TxProgress root s cfg) :
    WireFromTls r t ∨ ∃ m u, n < m ∧ InsideBio r (k+n) (k+m) ∧ TxProgress root u cfg ∧
      ((Linked r k m t cfg (_root_.Harness.Proofs.Headline.Transport.step cfg z act) u ∧
        TxFrame root u 0x722 d vs f) ∨
       (Linked r k m t cfg z u ∧
        (TxFrame root u 0x709 d vs f ∨ TxFrame root u 0x6d6 d vs f))) := by
  obtain ⟨a,issue,atCall,num,addr,len,data⟩ := q.issued
  rcases h.walkBio p run issue.path with done | ⟨i,le,next,prior⟩
  · exact .inl done
  rcases next.transmitQuiet p view dispatch ret atCall num addr len data seg with done |
      ⟨l,b,lt,edge,ready,ip,sp,kept,mem,res,gap⟩
  · exact .inl done
  obtain ⟨u,walk,qu,_,change,_⟩ := q.attempt issue edge ready ip sp kept mem
  have progress := v.scratch q change
  unfold txTarget at qu
  rcases res with ⟨failed,atReply⟩ | ⟨sent,atReply⟩
  · rcases atReply.walkBio p run walk with done | ⟨m,more,last,after⟩
    · exact .inl done
    refine .inr ⟨m,u,by omega,(prior.join gap).join after,progress,.inr ⟨last,?_⟩⟩
    rw [ite_eq_right failed] at qu
    by_cases again : (dword s 3).toNat < 1000000 ∧ gpr b 0 = -11
    · rw [ite_eq_left again] at qu
      exact .inr qu
    · rw [ite_eq_right again] at qu
      exact .inl qu
  · rcases atReply.walkBio p run walk with done | ⟨m,more,last,after⟩
    · exact .inl done
    rw [ite_eq_left sent] at qu
    exact .inr ⟨m,u,by omega,(prior.join gap).join after,progress,.inl ⟨last,qu⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
