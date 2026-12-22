import Harness.Proofs.ProcessTransportRecvSample
import Harness.Proofs.ProcessTransportBioRejoin
import Harness.Proofs.ProcessTransportCursorSession

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Proofs.ServiceObservable (arrival_iff)
open Kernel.Spec.PacketFilter
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {i k n t : Nat} {s u : Slot.CPU} {cfg : FilterConfig}
    {z : Socket} {peer : Peer} {f : SecureForeign}

theorem Session.receive (h : Session r k n t cfg z peer s) (cut : Horizon r k t)
    (view : ViewAt r k t) (lib : TlsLibraryContractAt r t) (pending : InLibrary r k i (k+n) f)
    (outer : ¬ CallbackSite (stackTop (Slot.cpu r (i+1))))
    (lt : k+n < t) (dest : Boundary r (k+n+1) u) (here : Http.Cpu.At u 0x1685)
    (sim : Simulates r k t) (network : Recv.NetworkCalls r k t cfg) :
    WireFromTls r t ∨ ∃ m v y q, n+1 < m ∧ Session r k m t cfg y q v ∧
      InLibrary r k i (k+m) f ∧ NoSend r (k+n) (k+m) ∧ (Dead s → Dead v) ∧
      Poll.Preserved z y ∧ RecvBlock.Completed u v cfg z y ∧
      RecvBlock.Observed (Slot.cpu r (k+n+1)) (Slot.cpu r (k+m)) cfg z y ∧
      bioArguments (Slot.cpu r (i+1)) (Slot.cpu r (k+n+1)) := by
  obtain ⟨_,dead,args,step⟩ := h.library cut view lib pending lt dest outer (.inr here.ip)
  rcases step with ⟨no,start⟩ | ⟨hit,_⟩
  · rcases RecvBlock.fromGuest cut view sim network start.link start.online start.network
        args here with done | ⟨m,v,y,more,last,ret,out,silent⟩
    · exact .inl done
    obtain ⟨q,net⟩ := ret.access
    have back := (Bio.resumeInside args (.inr (dest.rip.trans here.ip)) out.back).1
    have path : NoSend r (k+n+1) (k+m) := silent
    exact .inr ⟨m,v,y,q,more,⟨last,ret.online,net⟩,
      pending.throughCallback rfl (by omega) path outer back,no.join path,
      fun d => ret.dead (dead d),ret.same,ret,out,args⟩
  · have send := (arrival_iff.mp (Bool.and_eq_true_iff.mp hit).1).2.2
    have recv : (r.state (k+n+1)).cpu.RIP = pcAt 0x1685 := dest.rip.trans here.ip
    exact False.elim ((by decide : pcAt 0x1685 ≠ pcAt ServiceSite.sendBlock)
      (recv.symm.trans send))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
