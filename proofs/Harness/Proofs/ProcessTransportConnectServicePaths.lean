import Harness.Proofs.ProcessTransportConnectPaths
import Harness.Proofs.ProcessTransportConnectArrival

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Network.Fixture ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket} {s : Slot.CPU}

theorem Linked.setupConnectPath (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t) (ret : SendReturns r t)
    (atS : Setup.State s 0x155e) (live : Slot.Backed s.external.ram)
    (room : globalEnd + 336 ≤ (stackPtr s).toNat) (data : ConnectionData s cfg z)
    (idle : z.phase = .idle) :
    PollPath r k t cfg (∃ m v z', n < m ∧ Linked r k m t cfg z' v ∧
      Setup.Saved s v ∧ Setup.State v 0x1568 ∧
      z'.streams = z.streams ++ [[]] ∧ z'.q.pending = [] ∧
      (gpr v 0 = 0xffffffff ∨
       (gpr v 0 = 0 ∧ CloseWait v cfg z' ∧ memLoad v.external Global.state 32 = 2))) := by
  rcases h.openFromSetup p view forms atS live room data idle z.seed with
    done|⟨i,c,u,lo,link,a⟩
  · exact .cut done
  refine (link.netConnectPath p (p.simulates view forms) view (p.dispatches view) ret
      a.stack.frame a.stack.high idle a.data).bind ?_
  rintro ⟨m,v,z',seed,hi,last,_,res,same⟩
  obtain ⟨saved,state⟩ := a.resume res.back
  obtain ⟨streams,pending⟩ := same.openStreams idle res.active
  exact .returned ⟨m,v,z',by omega,last,saved,state,streams,pending,res.status⟩

theorem Linked.finishClosePath {d : Nat} {vs : List Word}
    (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t) (ret : SendReturns r t)
    (atS : Point s 0x1873 (d+1) vs) (live : Slot.Backed s.external.ram)
    (room : globalEnd + 320 ≤ (stackPtr s).toNat) (wait : CloseWait s cfg z) :
    PollPath r k t cfg (∃ m v z', n < m ∧ Linked r k m t cfg z' v ∧
      ConnectionData v cfg z' ∧ z'.phase = .idle ∧
      z'.streams = z.streams ∧ z'.q.pending = z.q.pending ∧
      Point v 0x1878 (d+1) vs ∧ Delta s v (stackPtr s).toNat ∧ SameFlags s v ∧
      stackPtr v = stackPtr s ∧ Kept s v) := by
  rcases h.closeFromFinish p view forms atS live room wait with done|⟨i,u,lo,link,a⟩
  · exact .cut done
  refine (link.netClosePath p (p.simulates view forms) view (p.dispatches view) ret
      a.stack.frame a.stack.high a.wait).bind ?_
  rintro ⟨m,v,z',hi,last,_,res⟩
  exact .returned ⟨m,v,z',by omega,last,res.data,res.idle,res.streams,res.pending,a.resume atS res.back⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
