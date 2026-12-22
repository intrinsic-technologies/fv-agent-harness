import Harness.Proofs.ProcessTransportAppReadCount
import Harness.Proofs.ProcessTransportAppReadTimers
import Harness.Proofs.ProcessTransportCursorPending

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

structure Run (r : KernelRun) (k t : Nat) : Prop where
  pinned : ∃ ed, PinnedRun r ed
  horizon : Horizon r k t
  first : FirstUser r.state k
  view : ViewAt r k t
  tls : TlsLibraryContractAt r t
  key : Main.bootKey r k ≠ none
  forms : ExecutesForms r t

structure Wire (r : KernelRun) (k t : Nat) : Prop extends Run r k t where
  send : SendReturns r t
  clock : AppClock
  path : AppSend.UnsentWalk
  step : AppSend.UnsentStep
  online : OnlineCalls

variable {r : KernelRun} {k n t j : Nat} {s q u d root : Slot.CPU} {vs : List Word}
    {cfg : FilterConfig} {z : Socket} {peer : Peer}

theorem Prepared.pending (a : Prepared s q u vs) (run : Run r k t)
    (lo : k ≤ j) (arrive : serviceArrival r j SecureForeign.mbedtls_ssl_read.pc = true)
    (ip : (r.state j).cpu.RIP = q.RIP) (b : Boundary r (j+1) u) :
    InLibrary r k j (j+1) .mbedtls_ssl_read ∧
      ¬ CallbackSite (Kernel.Spec.Machine.stackTop (slotCpu r (j+1))) := by
  obtain ⟨args,outer⟩ := a.sampled b
  have caller : ¬ mbedCode (r.state j).cpu.RIP := by rw [ip,a.path.ip]; unfold mbedCode; decide
  have code : mbedCode (r.state (j+1)).cpu.RIP := by
    rw [← b.agree.regs.rip,a.entry.rip]
    unfold mbedCode
    decide
  refine ⟨InLibrary.enter run.first run.key lo arrive caller args code ?_,outer⟩
  intro eq
  apply outer
  rw [eq]
  decide

theorem Wire.invoke (w : Wire r k t) (h : Live r k n t cfg z peer s True)
    (req : Request root s 0x17c7) :
    WireFromTls r t ∨ ∃ m y p d, n < m ∧ Live r k m t cfg y p d (0 ≤ (dword d 0).toInt) ∧ y.prior = z.prior ∧
      Resumed s d (bank root) := by
  obtain ⟨q,u,a⟩ := prepare req.point req.out req.len req.space
  rcases h.walk w.path w.horizon w.view w.forms a.path.clean
      (by rw [req.point.rip]; decide) (unchanged a.path.mem) with done | ⟨l,le,hq⟩
  · exact .inl done
  rcases w.step hq.session.link w.horizon w.view w.forms a.edge
      (by rw [a.path.ip]; decide) (by rw [a.entry.rip]; decide) (by rw [a.entry.rip]; decide)
      with done | ⟨o,later,_,link,quiet,arrive,ip⟩
  · exact .inl done
  have live := hq.keep w.view (by omega) link a.same quiet
  obtain ⟨lib,outer⟩ := a.pending w.toRun (j := k+o) (by omega)
    (arrive _ a.entry.rip) ip link.toBoundary
  obtain ⟨ed,pin⟩ := w.pinned
  rcases w.online pin w.horizon w.view w.tls w.forms w.send live.session lib outer live.eligible
      (fun _ => live.clear trivial) a.entry.mapped
      with done | ⟨m,y,p,d,lt,session,eligible,prior,_,_,back,clean⟩
  · exact .inl done
  exact .inr ⟨m,y,p,d,by omega,⟨session,eligible (by decide),fun good => clean (by decide) (fun _ => good)⟩,
    prior,a.restore back⟩

theorem Wire.finish {bs : Bytes} {P : Prop} (w : Wire r k t) (h : Live r k n t cfg z peer s P)
    (exit : Exit root s bs) :
    WireFromTls r t ∨ ∃ m v, n < m ∧ Live r k m t cfg z peer v P ∧ Result root v bs := by
  obtain ⟨v,⟨b,path,_,edge⟩,same,res,_⟩ := exit.finish
  have full := path.join (.one edge (by rw [res.rip]; decide))
  rcases w.path h.session.link w.horizon w.view w.forms full (by rw [exit.point.rip]; decide)
      with done | ⟨m,le,link,quiet,stuck⟩
  · exact .inl done
  have moves : s.RIP ≠ v.RIP := by rw [exit.point.rip,res.rip]; decide
  exact .inr ⟨m,v,Nat.lt_of_le_of_ne le (fun eq => moves (congrArg (·.RIP) (stuck eq))),
    h.keep w.view le link same quiet,res⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
