import Harness.Proofs.Guarantees.ReplyHistoryJournalClock
import Harness.Proofs.ProcessTransportAppReadClock
import Harness.Proofs.ProcessTransportCursorJournalClock

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ServiceObservable (arrival_iff serviceUser_iff)
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {start k n t j : Nat} {s x a : Slot.CPU}
    {cfg : FilterConfig} {z : Socket}

private theorem clockBuffer (call : ClockCall s x a j) :
    Window.Span Slot.pages (gpr a 6).toNat 16 := by
  have left : Window.Span Slot.pages (gpr a 6).toNat 8 := call.request.slot₁.safe
  have right : Window.Span Slot.pages (bump (gpr a 6) 8).toNat 8 := call.request.slot₂.safe
  rw [Window.advanced left (Nat.le_refl _)] at right
  intro i lt
  by_cases early : i < 8
  · exact left i early
  have hit := right (i-8) (by omega)
  rw [show (gpr a 6).toNat + 8 + (i-8) = (gpr a 6).toNat + i by omega] at hit
  exact hit

private theorem readTimer (h : JournalLinked start r k n t cfg z a)
    (p : Horizon r k t) (view : ViewAt r k t) (call : ClockCall s x a j) :
    JournalCut r start t ∨ ∃ m b value, n < m ∧ JournalLinked start r k m t cfg z b ∧
      (physicalEnv r k t).syscall a b ∧ Clock.Response a b value := by
  have site : CallbackSite a.RIP := by rw [call.request.pos.ip]; decide
  rcases h.issueQuiet p (p.dispatches view) (codeAt call.request.pos Ops.pinned279) site with
      cut | ⟨d,lo,lt,here,entry,_⟩
  · exact .inl cut
  have number := here.toBoundary.number (i := 32) call.request.syscall
  rcases here.syscallCut entry (by rw [number]; decide) with
      cut | ⟨m,later,hi,ret,journal⟩
  · exact .inl cut
  have result := view.clock 0 (k+d) (k+m) (by omega) (by omega) entry.call ret.next number
  have live : BoundaryBacked 0 (r.state (k+m)) :=
    view.backed 0 (k+m) (by omega) (by omega) ret.next.stop
  obtain ⟨b,back⟩ := resumeClock here.agree call.request.pos.ready here.mapped live
    ret.restore call.request.syscall (clockBuffer call)
  have ip : b.RIP = pcAt 0x27b := by
    rw [back.ip,entry.pc,call.request.pos.ip]
    rfl
  obtain ⟨value,resp⟩ := clockReply (a := a) (b := b) result back.ready ip
    back.sp back.saved back.delta back.result
  have after := ret.boundary view (by omega) hi back
  exact .inr ⟨m,b,value,by omega,⟨after,here.reach,hi,journal.1,journal.2⟩,
    entry.reply here.toBoundary ret hi after,resp⟩

theorem journalClock : JournalClock := by
  intro r start k n t i j d cfg z s x vs h p view forms frame push step target safe last
  have run : Simulates r k t := fun {_ _} edge => p.simulates view forms edge
  rcases h.retryProtected p (P := fun tick => Boundary r (tick+1) x)
      (fun tick lo => p.advance view forms step (by omega)) with
      cut | ⟨l,le,lt,source,dest,_⟩
  · exact .inl cut
  have entered := source.advance lt dest (by rw [push.rip]; decide)
  obtain ⟨a,call,walk⟩ := ask frame push
  rcases entered.walkQuiet p run walk (by rw [call.request.pos.ip]; decide) with
      cut | ⟨o,lo,requested,_⟩
  · exact .inl cut
  rcases readTimer requested p view call with cut | ⟨q,b,value,later,reply,edge,response⟩
  · exact .inl cut
  obtain ⟨u,back⟩ := resume call frame edge response target safe
  have allowed : JournalTarget u.RIP := by rw [back.frame.rip]; exact last.2
  rcases reply.walkLast p run back.cert allowed with cut | ⟨m,more,returned,_,prev⟩
  · exact .inl cut
  have moved : b.RIP ≠ u.RIP := by
    rw [response.ip,back.frame.rip]
    exact Ne.symm last.1
  have finish : k+m-1+1 = k+m := by omega
  refine .inr ⟨m,a,b,u,value,by omega,returned,⟨k+m-1,finish,?_⟩,call,edge,response,back⟩
  apply arrival_iff.mpr
  rw [finish]
  exact ⟨prev moved,serviceUser_iff.mpr returned.user,
    returned.agree.regs.rip.symm.trans back.frame.rip⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
