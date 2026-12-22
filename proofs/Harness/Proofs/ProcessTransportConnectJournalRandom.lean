import Harness.Proofs.ProcessTransportConnectLinked
import Harness.Proofs.ProcessTransportCursorJournalWalk
import Harness.Proofs.ProcessTransportCursorJournalClock

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {start k n t : Nat} {cfg : FilterConfig} {z : Socket}
    {s a u : Slot.CPU} {d : Nat} {vs : List (BitVec 64)}

theorem JournalLinked.networkExit (h : JournalLinked start r k n t cfg z s)
    (p : Horizon r k t) (run : Simulates r k t) (path : CertWalk s u)
    (last : JournalTarget u.RIP) (changed : s.RIP ≠ u.RIP) :
    JournalCut r start t ∨ ∃ m, n < m ∧ JournalLinked start r k m t cfg z u ∧
      NoSend r (k+n) (k+m) ∧ serviceUser r (k+m-1) = true := by
  rcases h.walkLast p run path last with done|⟨m,le,link,q,user⟩
  · exact .inl done
  refine .inr ⟨m,Nat.lt_of_le_of_ne le ?_,link,q,user changed⟩
  intro eq
  subst m
  exact changed (h.agree.regs.rip.trans link.agree.regs.rip.symm)

theorem JournalLinked.randomQuiet (h : JournalLinked start r k n t cfg z a)
    (p : Horizon r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (req : RandomRequest s a d vs) :
    JournalCut r start t ∨ ∃ m b u, n < m ∧ JournalLinked start r k m t cfg z b ∧
      RandomBack (physicalEnv r k t) s a b u d vs ∧ NoSend r (k+n) (k+m) := by
  have ok : CallbackSite a.RIP := by rw [req.frame.rip]; decide
  rcases h.issueQuiet p dispatch req.code ok with done|⟨j,lo,lt,here,entry,q⟩
  · exact .inl done
  have num := here.toBoundary.number (i := 33) req.number
  rcases here.nonSend p entry (by rw [num]; decide) with done|⟨m,ord,bound,ret,cut⟩
  · exact .inl done
  have live : BoundaryBacked 0 (r.state (k+m)) :=
    view.backed 0 (k+m) (by omega) (by omega) ret.next.stop
  obtain ⟨b,back⟩ := resumeRandom here.agree req.frame.ready here.mapped live
    ret.restore req.number req.length req.span
  have ip : b.RIP = pcAt 0x2c5 := by
    rw [back.ip,entry.pc,req.frame.rip]
    rfl
  have after := ret.boundary view (by omega) bound back
  obtain ⟨u,resp⟩ := req.resume (entry.reply here.toBoundary ret bound after) back.ready ip
    back.sp back.saved back.delta
  exact .inr ⟨m,b,u,by omega,⟨after,here.reach,bound,cut.1,cut.2⟩,resp,
    q.join (.kernel entry.call ret.next (here.agree.regs.rip ▸ ok))⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
