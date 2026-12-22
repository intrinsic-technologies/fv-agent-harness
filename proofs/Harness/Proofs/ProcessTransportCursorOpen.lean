import Harness.Proofs.ProcessTransportCursorForms

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Startup (pcAt)
open Kernel.Spec.PacketFilter
open JobChannel.Network.Fixture (Seed)
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ServiceObservable (serviceUser_iff arrival_iff)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n t : Nat} {s u : Slot.CPU}
    {cfg : FilterConfig} {z : Socket}

theorem Linked.serviceEdge (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t)
    (edge : ServiceStep s u) (dest : u.RIP ≠ pcAt 0x2a3) (notSend : u.RIP ≠ pcAt 0x1630) :
    WireFromTls r t ∨ ∃ m, n < m ∧ Linked r k m t cfg z u ∧
      (CallbackSite s.RIP → NoSend r (k+n) (k+m)) := by
  rcases h.retryProtected p (P := fun j => Boundary r (j+1) u)
      (fun j lo => p.advance view forms edge (by omega)) with done | ⟨m,le,lt,link,out,prev⟩
  · exact .inl done
  have miss : serviceArrival r (k+m) ServiceSite.sendBlock = false :=
    Bool.eq_false_iff.mpr fun bad => notSend (out.agree.regs.rip.trans (arrival_iff.mp bad).2.2)
  have quiet : Quiet r (k+m) := by
    constructor
    · exact Bool.eq_false_iff.mpr fun bad =>
        dest (out.agree.regs.rip.trans (arrival_iff.mp bad).2.2)
    · rw [callbackEntry,miss,Bool.false_and]
  have last : Linked r k (m+1) t cfg z u :=
    ⟨out,⟨link.toRecorded.quiet quiet,(sameAtUser p.frames lt link.user.1).trans link.frames⟩,lt⟩
  exact .inr ⟨m+1,by omega,last,fun site =>
    (prev site).join (.one (link.agree.regs.rip ▸ site) miss)⟩

theorem Linked.serviceStep (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t)
    (edge : ServiceStep s u) (dest : u.RIP ≠ pcAt 0x2a3) (notSend : u.RIP ≠ pcAt 0x1630) :
    WireFromTls r t ∨ ∃ m, n < m ∧ Linked r k m t cfg z u := by
  rcases h.serviceEdge p view forms edge dest notSend with done | ⟨m,lt,last,_⟩
  · exact .inl done
  · exact .inr ⟨m,lt,last⟩

theorem Linked.helperStep (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t)
    (edge : ServiceStep s u) (dest : u.RIP ≠ pcAt 0x2a3) (notSend : u.RIP ≠ pcAt 0x1630)
    (site : CallbackSite s.RIP) :
    WireFromTls r t ∨ ∃ m, n < m ∧ Linked r k m t cfg z u ∧ NoSend r (k+n) (k+m) := by
  rcases h.serviceEdge p view forms edge dest notSend with done | ⟨m,lt,last,quiet⟩
  · exact .inl done
  · exact .inr ⟨m,lt,last,quiet site⟩

theorem Linked.connectCall (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t)
    (edge : ServiceStep s u) (dest : u.RIP = pcAt 0x2a3)
    (idle : z.phase = .idle) (seed : Seed) :
    WireFromTls r t ∨ ∃ m, n < m ∧ Linked r k m t cfg (netConnect z seed) u := by
  rcases h.retry p (P := fun j => Boundary r (j+1) u)
      (fun j lo => p.advance view forms edge (by omega)) with done | ⟨m,le,lt,link,out⟩
  · exact .inl done
  have entered : serviceArrival r (k+m) ServiceSite.connect = true :=
    arrival_iff.mpr ⟨serviceUser_iff.mpr link.user,serviceUser_iff.mpr out.user,
      out.agree.regs.rip.symm.trans dest⟩
  exact .inr ⟨m+1,by omega,out,link.toAtCut.connect p.frames lt idle entered seed,lt⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
