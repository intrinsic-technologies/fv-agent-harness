import Harness.Proofs.ProcessTransportCursorNetwork
import Harness.Proofs.ProcessTransportProgress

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

theorem Linked.sendCheck (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (q : TxFrame root s 0x6d6 d vs f) (v : TxProgress root s cfg) :
    WireFromTls r t ∨ ∃ m u, n ≤ m ∧ Linked r k m t cfg z u ∧
      InsideBio r (k+n) (k+m) ∧ TxProgress root u cfg ∧
      (TxFrame root u 0x6e4 d vs f ∨ (n < m ∧ TxFrame root u 0x751 d vs f)) := by
  rcases q.check (physicalEnv r k t) with ⟨u,path,mem,qu⟩ | ⟨x,y,a,path,req,back⟩
  · rcases h.walkBio p run path with done | ⟨m,le,last,quiet⟩
    · exact .inl done
    exact .inr ⟨m,u,le,last,quiet,v.scratch q (.still mem),.inl qu⟩
  rcases h.walkBio p run (path.join req.cert) with done | ⟨i,le,atCall,before⟩
  · exact .inl done
  rcases atCall.clockBio p view dispatch req with done | ⟨l,b,value,lt,atReply,edge,reply,gap⟩
  · exact .inl done
  obtain ⟨u,walk,qu,change⟩ := back b value edge reply
  rcases atReply.walkBio p run walk with done | ⟨m,more,last,after⟩
  · exact .inl done
  refine .inr ⟨m,u,by omega,last,(before.join gap).join after,v.scratch q change,?_⟩
  cases test : txAllowed s value <;> rw [test] at qu
  · exact .inr ⟨by omega,qu⟩
  · exact .inl qu

end JobChannel.HTTPS.Agent.ServiceElf.Transport
