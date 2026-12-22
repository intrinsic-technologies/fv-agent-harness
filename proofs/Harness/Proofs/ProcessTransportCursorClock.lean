import Harness.Proofs.ProcessTransportCursorCall
import Harness.Proofs.ProcessTransportPollClockReply

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n t i : Nat} {s x a : Slot.CPU}
  {cfg : FilterConfig} {z : Socket}

theorem Boundary.number {j : Nat} (h : Boundary r j s) (num : gpr s 0 = BitVec.ofNat 64 i)
    (small : i < 2^64 := by decide) : nr r.state j = i := by
  have eq : gpr s 0 = (r.state j).cpu.GPR[0] := h.agree.regs.gpr ⟨0,by decide⟩
  rw [ProcessView.nr,← eq,num]
  change i % 2^64 = i
  exact Nat.mod_eq_of_lt small

variable [zone : SiteScope]

theorem Linked.clockQuiet (h : Linked r k n t cfg z a) (p : Horizon r k t)
    (view : ViewAt r k t) (dispatch : Dispatches r k t) (call : CertClockCall s x a i) :
    WireFromTls r t ∨ ∃ m b value, n < m ∧ Linked r k m t cfg z b ∧
      (physicalEnv r k t).syscall a b ∧ Clock.Response a b value ∧ NoSend r (k+n) (k+m) := by
  have site : CallbackSite a.RIP := by rw [call.request.pos.ip]; decide
  rcases h.issueQuiet p dispatch (codeAt call.request.pos Ops.pinned279) site with done |
    ⟨d,lo,lt,here,entry,prior⟩
  · exact .inl done
  have number := here.toBoundary.number (i := 32) call.request.syscall
  rcases here.nonSend p entry (by rw [number]; decide) with done | ⟨m,ord,hi,ret,cut⟩
  · exact .inl done
  have result := view.clock 0 (k+d) (k+m) (by omega) (by omega) entry.call ret.next number
  have live : BoundaryBacked 0 (r.state (k+m)) :=
    view.backed 0 (k+m) (by omega) (by omega) ret.next.stop
  obtain ⟨b,back⟩ := resumeClock here.agree call.request.pos.ready here.mapped live
    ret.restore call.request.syscall call.span
  have ip : b.RIP = pcAt 0x27b := by
    rw [back.ip,entry.pc,call.request.pos.ip]
    rfl
  obtain ⟨value,resp⟩ := clockReply (a := a) (b := b) result back.ready ip
    back.sp back.saved back.delta back.result
  have after := ret.boundary view (by omega) hi back
  exact .inr ⟨m,b,value,by omega,⟨after,cut,hi⟩,
    entry.reply here.toBoundary ret hi after,resp,prior.join (.kernel entry.call ret.next (here.agree.regs.rip ▸ site))⟩

theorem Linked.clock (h : Linked r k n t cfg z a) (p : Horizon r k t)
    (view : ViewAt r k t) (dispatch : Dispatches r k t) (call : CertClockCall s x a i) :
    WireFromTls r t ∨ ∃ m b value, n < m ∧ Linked r k m t cfg z b ∧
      (physicalEnv r k t).syscall a b ∧ Clock.Response a b value := by
  rcases h.clockQuiet p view dispatch call with done | ⟨m,b,v,lt,link,edge,reply,_⟩
  · exact .inl done
  · exact .inr ⟨m,b,v,lt,link,edge,reply⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
