import Harness.Proofs.ProcessTransportCursorJournalWalk
import Harness.Proofs.ProcessTransportCursorClock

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

variable {r : KernelRun} {start k n t i : Nat} {s x a : Slot.CPU}
  {cfg : FilterConfig} {z : Socket}

open _root_.Harness.Proofs.ProcessSlotTransport (CodeAt)

theorem JournalLinked.issueQuiet (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (dispatch : Dispatches r k t) (code : CodeAt s [15,5]) (site : CallbackSite s.RIP) :
    JournalCut r start t ∨
      ∃ m, n ≤ m ∧ k+m < t ∧ JournalLinked start r k m t cfg z s ∧ Entered r (k+m) t s ∧ NoSend r (k+n) (k+m) :=
  h.retryQuiet p (P := fun j => Entered r j t s)
    (fun j lo hi atJ => dispatch (by omega) hi atJ code) site

theorem JournalLinked.syscallCut (h : JournalLinked start r k n t cfg z s)
    (entry : Entered r (k+n) t s) (allowed : nr r.state (k+n) ∈ [32,33,34,35]) :
    JournalCut r start t ∨
      ∃ m, n < m ∧ k+m ≤ t ∧ Resumed r (k+n) (k+m) ∧ JournalCut r start (k+m) := by
  have off : ¬ User r.state (k+n+1) 0 := by
    intro post
    have bad := post.1.symm.trans entry.call.2.2.1
    contradiction
  rcases entry.later with gap | ⟨d,hi,back⟩
  · exact .inl (JournalCut.gap h.cut gap off (fun _ => allowed))
  · have ord := back.next.order
    have eq : k+(d-k) = d := by omega
    have ret : Resumed r (k+n) (k+(d-k)) := by rw [eq]; exact back
    exact .inr ⟨d-k,by omega,by omega,ret,JournalCut.gap h.cut ret.next.away off (fun _ => allowed)⟩

theorem JournalLinked.nonSend (h : JournalLinked start r k n t cfg z s) (_p : Horizon r k t)
    (entry : Entered r (k+n) t s) (allowed : nr r.state (k+n) ∈ [32,33,34,35]) :
    JournalCut r start t ∨
      ∃ m, n < m ∧ k+m ≤ t ∧ Resumed r (k+n) (k+m) ∧ JournalCut r start (k+m) :=
  h.syscallCut entry allowed

theorem JournalLinked.clockQuiet (h : JournalLinked start r k n t cfg z a) (p : Horizon r k t)
    (view : ViewAt r k t) (dispatch : Dispatches r k t) (call : CertClockCall s x a i) :
    JournalCut r start t ∨ ∃ m b value, n < m ∧ JournalLinked start r k m t cfg z b ∧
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
  exact .inr ⟨m,b,value,by omega,⟨after,here.reach,hi,cut.1,cut.2⟩,
    entry.reply here.toBoundary ret hi after,resp,prior.join (.kernel entry.call ret.next (here.agree.regs.rip ▸ site))⟩

theorem JournalLinked.clock (h : JournalLinked start r k n t cfg z a) (p : Horizon r k t)
    (view : ViewAt r k t) (dispatch : Dispatches r k t) (call : CertClockCall s x a i) :
    JournalCut r start t ∨ ∃ m b value, n < m ∧ JournalLinked start r k m t cfg z b ∧
      (physicalEnv r k t).syscall a b ∧ Clock.Response a b value := by
  rcases h.clockQuiet p view dispatch call with done | ⟨m,b,v,lt,link,edge,reply,_⟩
  · exact .inl done
  · exact .inr ⟨m,b,v,lt,link,edge,reply⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
