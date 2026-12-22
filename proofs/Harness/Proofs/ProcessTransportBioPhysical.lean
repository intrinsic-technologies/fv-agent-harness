import Harness.Proofs.ProcessTransportBioInterior
import Harness.Proofs.ProcessTransportBioBranch
import Harness.Proofs.ProcessTransportBioCall
import Harness.Proofs.ProcessTransportCursorPrefix

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k l n t cut used : Nat} {root s : Slot.CPU}
    {cfg : FilterConfig} {z : Socket} {peer : Peer} {bs rest : Bytes}
    {vs : List Word} {ptr : Word}

theorem Sending.beginAt (h : Sending s cfg z peer cut ptr bs rest 0)
    (frame : Launch.Machine.Frame s 0xc22 (l+43) (pcAt 0x166c :: vs))
    (below : (stackPtr s).toNat ≤ cut)
    (pointer : gpr s 7 = ptr) (len : (gpr s 6).toNat = bs.length)
    (link : Linked r k n t cfg z s) (p : Horizon r k t) (run : Simulates r k t) :
    WireFromTls r t ∨ ∃ m u, n ≤ m ∧ Linked r k m t cfg z u ∧ InsideBio r (k+n) (k+m) ∧
      (Ended s u cfg z peer cut ptr bs rest 0 ∨ Head s u cfg z peer cut ptr bs rest 0 (l+36) vs) := by
  obtain ⟨u,w,result⟩ := h.start (n := l+36) frame below pointer len
  rcases link.walkBio p run w with done | ⟨m,le,next,q⟩
  · exact .inl done
  · exact .inr ⟨m,u,le,next,q,result.imp_left Early.ended⟩

theorem Head.pushAt (h : Head root s cfg z peer cut ptr bs rest used (l+36) vs)
    (link : Linked r k n t cfg z s) (p : Horizon r k t) (run : Simulates r k t) :
    let len := count used bs.length z.q.buf.length
    let next := xportSend z len
    WireFromTls r t ∨ ∃ m a b, n < m ∧ Linked r k m t cfg next b ∧ InsideBio r (k+n) (k+m) ∧
      BeforePush root a cfg next peer cut ptr bs rest used len (l+36) vs ∧
      Called a b cfg next peer cut ptr bs rest (used+len) (l+35) 0xceb 0xc9f := by
  let len := count used bs.length z.q.buf.length
  obtain ⟨a,w,before⟩ := h.enqueue (k := l+34)
  rcases link.walkBio p run w with done | ⟨m,le,atStore,q⟩
  · exact .inl done
  have moved : Linked r k m t cfg (xportSend z len) a :=
    ⟨atStore.toBoundary,atStore.toAtCut.copy h.state.pending.online len,atStore.bound⟩
  obtain ⟨b,call⟩ := before.call (k := l)
  rcases moved.stepBio p run call.cert with done | ⟨j,lt,out,last⟩
  · exact .inl done
  · exact .inr ⟨j,a,b,Nat.lt_of_le_of_lt le lt,out,q.join last,before,call⟩

theorem Checking.pollAt (h : Checking root s cfg z peer cut ptr bs rest used (l+36) vs 0xcb6)
    (link : Linked r k n t cfg z s) (p : Horizon r k t) (run : Simulates r k t) :
    WireFromTls r t ∨ ∃ m b, n < m ∧ Linked r k m t cfg z b ∧ InsideBio r (k+n) (k+m) ∧
      Called s b cfg z peer cut ptr bs rest used (l+35) 0x75d 0xcbb := by
  obtain ⟨b,call⟩ := h.call
  rcases link.stepBio p run call.cert with done | ⟨j,lt,out,last⟩
  · exact .inl done
  · exact .inr ⟨j,b,lt,out,last,call⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
