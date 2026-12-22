import Harness.Proofs.ProcessTransportCursorJournalClock
import Harness.Proofs.ProcessTransportCursorNetwork

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessWire (Bell NoBell)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {start j l k n t : Nat} {s : Slot.CPU}
  {cfg : FilterConfig} {z : Socket} {f : ByteArray}
  {a : _root_.Harness.Proofs.Headline.Transport.Action}

theorem JournalLinked.receiveQuiet (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (view : ViewAt r k t) (dispatch : Dispatches r k t) (pos : Http.Cpu.At s 0xef3)
    (num : gpr s 0 = 35) (buffer : gpr s 7 = Global.rxf) (len : gpr s 6 = 2048) :
    JournalCut r start t ∨ ∃ m b, n < m ∧ JournalLinked start r k m t cfg z b ∧
      (physicalEnv r k t).syscall s b ∧ ReadyToStep b ∧ b.RIP = pcAt 0xef5 ∧
      stackPtr b = stackPtr s ∧ Kept s b ∧
      Binary.Change s b (gpr s 7).toNat ((gpr s 7).toNat + (gpr s 6).toNat) ∧ NoSend r (k+n) (k+m) := by
  have site : CallbackSite s.RIP := by rw [pos.ip]; decide
  rcases h.issueQuiet p dispatch (codeAt pos Ops.pinnedef3) site with done | ⟨d,lo,lt,here,entry,prior⟩
  · exact .inl done
  have number := here.toBoundary.number (i := 35) num
  rcases here.nonSend p entry (by rw [number]; decide) with done | ⟨m,ord,hi,ret,cut⟩
  · exact .inl done
  have live : BoundaryBacked 0 (r.state (k+m)) :=
    view.backed 0 (k+m) (by omega) (by omega) ret.next.stop
  have span : Window.Span Slot.pages (gpr s 7).toNat (gpr s 6).toNat := by
    rw [buffer,len]
    exact (show Slot.Area Global.rxf 2048 from .inl ⟨by decide,by decide⟩).span
  obtain ⟨b,back⟩ := resumeReceive here.agree pos.ready here.mapped live ret.restore num span
  have after := ret.boundary view (by omega) hi back
  exact .inr ⟨m,b,by omega,⟨after,here.reach,hi,cut.1,cut.2⟩,entry.reply here.toBoundary ret hi after,
    back.ready,by rw [back.ip,entry.pc,pos.ip]; rfl,back.sp,back.saved,back.delta,
    prior.join (.kernel entry.call ret.next (here.agree.regs.rip ▸ site))⟩

private theorem journalResumeTx (before : Boundary r j s) (ready : ReadyToStep s)
    (back : Resumed r j l) (live : BoundaryBacked 0 (r.state l))
    (number : nr r.state j = 34) :
    ∃ b, SlotReturn 0 r.state j l s b 0 0 := by
  refine resumeBounded before.agree ready before.mapped live back.restore
    (by rw [number]; decide) (fun _ bad => False.elim (Nat.not_lt_zero _ bad)) ?_
  intro ptr
  unfold ProcessView.nr at number
  simp [ProcessView.output,number]

theorem JournalLinked.transmitQuiet (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (pos : Http.Cpu.At s 0xef3) (num : gpr s 0 = 34) (buffer : gpr s 7 = Global.txf)
    (len : (gpr s 6).toNat = f.size) (bytes : Resident s.external Global.txf f.data.toList)
    (seg : Segment cfg z a f) :
    JournalCut r start t ∨ ∃ m b, n < m ∧ (physicalEnv r k t).syscall s b ∧
      ReadyToStep b ∧ b.RIP = pcAt 0xef5 ∧ stackPtr b = stackPtr s ∧
      Kept s b ∧ Binary.Change s b 0 0 ∧
      ((gpr b 0 ≠ gpr s 6 ∧ JournalLinked start r k m t cfg z b) ∨
       (gpr b 0 = gpr s 6 ∧ JournalLinked start r k m t cfg
         (_root_.Harness.Proofs.Headline.Transport.step cfg z a) b)) ∧ NoSend r (k+n) (k+m) := by
  have site : CallbackSite s.RIP := by rw [pos.ip]; decide
  rcases h.issueQuiet p dispatch (codeAt pos Ops.pinnedef3) site with done | ⟨d,lo,lt,here,entry,prior⟩
  · exact .inl done
  have issue : Sending r (k+d) s f :=
    ⟨entry.call,here.mapped,⟨_,here.agree⟩,num,buffer,len,bytes⟩
  rcases here.syscallCut entry (by rw [issue.args.1]; decide) with done | ⟨m,ord,hi,returned,cut⟩
  · exact .inl done
  have live : BoundaryBacked 0 (r.state (k+m)) :=
    view.backed 0 (k+m) (by omega) (by omega) returned.next.stop
  obtain ⟨b,back⟩ := journalResumeTx here.toBoundary pos.ready returned live issue.args.1
  have post := returned.boundary view (by omega) hi back
  have ip : b.RIP = pcAt 0xef5 := by rw [back.ip,entry.pc,pos.ip]; rfl
  have edge := entry.reply here.toBoundary returned hi post
  have quiet := prior.join (.kernel entry.call returned.next (here.agree.regs.rip ▸ site))
  refine .inr ⟨m,b,by omega,edge,back.ready,ip,back.sp,back.saved,back.delta,?_,quiet⟩
  by_cases sent : gpr b 0 = gpr s 6
  · exact .inr ⟨sent,post,.next a here.reach seg.enabled,hi,cut.1,cut.2⟩
  · exact .inl ⟨sent,post,here.reach,hi,cut.1,cut.2⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
