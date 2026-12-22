import Harness.Proofs.ProcessTransportCursorJournalNetwork
import Harness.Proofs.ProcessTransportPollRxReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {origin j l k n t slots count : Nat} {s : Slot.CPU}
    {cfg : FilterConfig} {z : Socket} {vs : List CoreTransfer.Word}

theorem journalReceive (h : JournalLinked origin r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (frame : Launch.Machine.Frame s 0x785 (slots+2) vs) (i : Iteration s count) :
    JournalCut r origin t ∨ ∃ m a b u, n < m ∧ JournalLinked origin r k m t cfg z u ∧
      RxIssue s a slots vs ∧ RxBack (physicalEnv r k t) s a b u (slots+2) vs ∧
      Iteration u count ∧ NoSend r (k+n) (k+m) := by
  obtain ⟨a,issue⟩ := rxIssue frame i
  rcases h.walkQuiet p run issue.path (by rw [issue.frame.rip]; decide) with done | ⟨d,le,start,before⟩
  · exact .inl done
  have pos : Http.Cpu.At a 0xef3 :=
    ⟨issue.frame.mapped,issue.frame.ready,issue.frame.wide,issue.frame.rip⟩
  rcases start.receiveQuiet p view dispatch pos issue.number issue.buffer issue.length with
    done | ⟨l,b,lt,back,edge,ready,ip,sp,kept,delta,across⟩
  · exact .inl done
  obtain ⟨u,result⟩ := issue.resume frame edge ready ip sp kept delta
  rcases back.walkQuiet p run result.cert (by rw [result.frame.rip]; decide) with done | ⟨m,last,final,after⟩
  · exact .inl done
  exact .inr ⟨m,a,b,u,by omega,final,issue,result,i.kept result.saved,
    before.join (across.join after)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
