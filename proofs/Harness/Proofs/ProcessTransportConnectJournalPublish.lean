import Harness.Proofs.ProcessTransportConnectJournalSent
import Harness.Proofs.ProcessTransportConnectRepeat
import Harness.Proofs.ProcessTransportJournalSendSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter Kernel.Spec.PinnedKernel
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Network.Fixture ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
local notation "Fr" => Launch.Machine.Frame

variable {start : Nat}

section
variable {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket}
    {s root : Slot.CPU} {pad : Word}

theorem JournalLinked.connectToPoll (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (tx : JournalSendSegment) (atS : ConnectPoint root s pad cfg z 0x36c) :
    JournalCut r start t ∨ ∃ m u z', n < m ∧ JournalLinked start r k m t cfg z' u ∧
      NoSend r (k+n) (k+m) ∧ Poll.Preserved z z' ∧
      (JournalConnectBack r (k+m) root u cfg z' ∨
       (z'.phase = .sentSyn ∧ ConnectPoint root u pad cfg z' 0x3ac)) := by
  rcases h.connectTick p run view dispatch atS with done|⟨l,v,lt,here,pre,choice⟩
  · exact .inl done
  rcases choice with back|send|wait
  · exact .inr ⟨l,v,z,lt,here,pre,.refl z,.inl back⟩
  · rcases here.connectAsk p run send with done|⟨i,a,win,le,ask,mid,call,w,args,stamp,seg⟩
    · exact .inl done
    rcases tx (d := 16) ask p run view dispatch call.frame w.access w.route
        stamp args seg (by decide) (by decide) (by decide) with done|⟨j,b,ok,hi,reply,quiet,res⟩
    · exact .inl done
    rcases reply.connectAfterSyn (win := win) (ok := ok) p run send call w res with
      done|⟨m,u,last,link,post,out⟩
    · exact .inl done
    exact .inr ⟨m,u,_,by omega,link,pre.join (mid.join (quiet.join post)),
      .syn cfg z win ok,out⟩
  · exact .inr ⟨l,v,z,lt,here,pre,.refl z,.inr wait⟩

theorem JournalLinked.closePublish (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (tx : JournalSendSegment) (atS : ClosePoint root s pad cfg z 0xbea) :
    JournalCut r start t ∨ ∃ m u z', JournalClosed start r k n m t cfg z' root u ∧ Poll.Preserved z z' := by
  rcases h.closeChoice p run atS with done|⟨m,u,last⟩|⟨i,v,a,peer,le,ask,pre,atV,call,w,args,stamp,seg⟩
  · exact .inl done
  · exact .inr ⟨m,u,z,last,.refl z⟩
  rcases tx (d := 16) ask p run view dispatch call.frame w.access w.route
      stamp args seg (by decide) (by decide) (by decide) with done|⟨j,b,ok,hi,reply,quiet,res⟩
  · exact .inl done
  rcases reply.closeAfterFin (ok := ok) (peer := peer) p run atV call w res with done|⟨m,u,last⟩
  · exact .inl done
  exact .inr ⟨m,u,_,last.before (by omega) (pre.join quiet),.fin cfg z peer ok⟩

end

end JobChannel.HTTPS.Agent.ServiceElf.Transport
