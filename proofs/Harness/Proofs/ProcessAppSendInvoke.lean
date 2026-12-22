import Harness.Proofs.ProcessAppSendClock
import Harness.Proofs.ProcessAppSendSample
import Harness.Proofs.ProcessAppSendSteps
import Harness.Proofs.ProcessTransportCursorLaunch

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

structure Context (r : KernelRun) (k t : Nat) : Prop where
  pinned : ∃ ed, PinnedRun r ed
  horizon : Horizon r k t
  view : ViewAt r k t
  first : FirstUser r.state k
  key : Main.bootKey r k ≠ none
  tls : TlsLibraryContractAt r t
  forms : ExecutesForms r t

structure Wire (r : KernelRun) (k t : Nat) : Prop extends Context r k t where
  send : SendReturns r t
  clock : AppRead.AppClock
  calls : OnlineCalls

structure Live (r : KernelRun) (k n t : Nat) (cfg : FilterConfig)
    (z : Socket) (peer : Peer) (s : Slot.CPU) (resume : Prop) : Prop where
  session : Session r k n t cfg z peer s
  active : QueueProof.Eligible r k n z s
  clear : resume → QueueProof.Clear z s

variable {r : KernelRun} {k n j t : Nat} {s a b u q : Slot.CPU} {vs : List Word} {xs : Bytes}
    {cfg : FilterConfig} {z : Socket} {peer : Peer}

theorem Live.weaken {P Q : Prop} (h : Live r k n t cfg z peer s P) (imp : Q → P) :
    Live r k n t cfg z peer s Q :=
  ⟨h.session,h.active,fun q => h.clear (imp q)⟩

theorem Live.walk {P : Prop} (h : Live r k n t cfg z peer s P) (w : Wire r k t)
    (path : CleanWalk s u) (src : BeforeClose s.RIP) (same : SameTransport s u) :
    WireFromTls r t ∨ ∃ m, n ≤ m ∧ Live r k m t cfg z peer u P ∧ (n = m → s = u) := by
  rcases unsentWalk h.session.link w.horizon w.view w.forms path src
      with done | ⟨m,le,link,quiet,stuck⟩
  · exact .inl done
  exact .inr ⟨m,le,⟨h.session.preserve w.view link same,h.active.preserve le same quiet,
    fun ok => (h.clear ok).preserve same⟩,stuck⟩

theorem Prepared.pending (h : Prepared s q u vs xs a b) (ctx : Context r k t)
    (lo : k ≤ j) (hit : serviceArrival r j SecureForeign.mbedtls_ssl_write.pc = true)
    (ip : (r.state j).cpu.RIP = q.RIP) (entry : Boundary r (j+1) u) :
    InLibrary r k j (j+1) .mbedtls_ssl_write ∧
      ¬ CallbackSite (Kernel.Spec.Machine.stackTop (slotCpu r (j+1))) := by
  have caller : ¬ mbedCode (r.state j).cpu.RIP := by rw [ip,h.path.ip]; unfold mbedCode; decide
  have inside : mbedCode (r.state (j+1)).cpu.RIP := by
    rw [← entry.agree.regs.rip,h.point.rip]
    unfold mbedCode
    decide
  have back : Kernel.Spec.Machine.stackTop (slotCpu r (j+1)) = pcAt 0x1764 :=
    entry.projection.top.trans h.point.bank.top
  refine ⟨InLibrary.enter ctx.first ctx.key lo hit caller (writeArguments entry h.attempt)
    inside ?_,?_⟩ <;> rw [back] <;> decide

theorem Wire.invoke (w : Wire r k t) (h : Live r k n t cfg z peer s True)
    (point : Secure.Point s 0x1744 6 vs) (prep : Prepared s q u vs xs a b) :
    WireFromTls r t ∨ ∃ m y p d, n < m ∧ Live r k m t cfg y p d (0 ≤ (dword d 0).toInt) ∧
      Secure.Point d 0x1764 6 vs ∧ WroteChunk (environment r k t) s d xs a b := by
  rcases h.walk w prep.path.clean (by rw [point.rip]; decide) (sameMemory prep.path.mem)
      with done | ⟨l,le,before,_⟩
  · exact .inl done
  rcases unsentStep before.session.link w.horizon w.view w.forms prep.step
      (by rw [prep.path.ip]; decide) (by rw [prep.point.rip]; decide) (by rw [prep.point.rip]; decide)
      with done | ⟨o,later,_,link,quiet,arrive,ip⟩
  · exact .inl done
  have live := before.session.preserve w.view link prep.same
  have eligible := before.active.preserve (m := o+1) (by omega) prep.same quiet
  have hit : serviceArrival r (k+o) SecureForeign.mbedtls_ssl_write.pc = true :=
    arrive _ prep.point.rip
  obtain ⟨lib,outer⟩ := prep.pending w.toContext (j := k+o) (by omega) hit ip link.toBoundary
  obtain ⟨ed,pin⟩ := w.pinned
  rcases w.calls pin w.horizon w.view w.tls w.forms w.send live lib outer eligible
      (fun _ => (before.clear trivial).preserve prep.same) prep.point.mapped
      with done | ⟨m,y,p,d,lt,session,active,_,_,_,back,clean⟩
  · exact .inl done
  have result := foreignReturn (k := k) (i := k+o) (j := k+m) (by omega) (by omega)
    session.link.bound link.toBoundary session.link.toBoundary hit lib.args back
  exact .inr ⟨m,y,p,d,by omega,⟨session,active (by decide),fun good => clean (by decide) (fun _ => good)⟩,
    prep.returned result⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
