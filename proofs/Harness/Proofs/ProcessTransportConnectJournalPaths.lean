import Harness.Proofs.ProcessTransportPollJournalInterface
import Harness.Proofs.ProcessTransportConnectJournalPublish
import Harness.Proofs.ProcessTransportConnectJournalPolling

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

theorem JournalLinked.connectIteration (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (tx : JournalSendSegment)
    (opening : Poll.JournalOpeningCall r k t cfg) (atS : ConnectPoint root s pad cfg z 0x36c) :
    JournalCut r start t ∨ (∃ m u z', n < m ∧ JournalLinked start r k m t cfg z' u ∧
      NoSend r (k+n) (k+m) ∧ Poll.Preserved z z' ∧
      (JournalConnectBack r (k+m) root u cfg z' ∨ ConnectPoint root u pad cfg z' 0x36c)) := by
  rcases h.connectToPoll p run view dispatch tx atS with done|⟨l,v,y,lt,here,pre,same,choice⟩
  · exact .inl done
  rcases choice with exit|⟨syn,point⟩
  · exact .inr ⟨l,v,y,lt,here,pre,same,.inl exit⟩
  rcases here.connectPollCall p run point with done|⟨i,a,lo,ask,mid,enter,w⟩
  · exact .inl done
  rcases opening (d := 0) ask enter.frame w.access w.route w.socket syn w.size with
    done|⟨j,b,z',hi,reply,resp,q⟩
  · exact .inl done
  rcases reply.connectAfterPoll p run point enter resp with done|⟨m,u,le,last,post,out⟩
  · exact .inl done
  exact .inr ⟨m,u,z',by omega,last,pre.join (mid.join (q.join post)),same.trans resp.same,out⟩

theorem JournalLinked.closeIteration (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (online : Poll.JournalOnlineCall r k t cfg)
    (atS : ClosePoint root s pad cfg z 0xbd7) :
    JournalCut r start t ∨ (∃ m u z', n < m ∧ JournalLinked start r k m t cfg z' u ∧
      NoSend r (k+n) (k+m) ∧ Poll.Preserved z z' ∧
      (ClosePoint root u pad cfg z' 0xbea ∨ ClosePoint root u pad cfg z' 0xbd7)) := by
  rcases h.closeTick p run view dispatch atS with done|⟨l,v,lt,pre,choice⟩
  · exact .inl done
  rcases choice with ⟨last,exit⟩|⟨a,ask,point,enter,w⟩
  · exact .inr ⟨l,v,z,lt,last,pre,.refl z,.inl exit⟩
  obtain ⟨peer,atPeer⟩ := w.peer
  rcases online (d := 0) (j := 0xbe6) ask enter.frame w.access w.route w.socket atPeer
      w.phase (by decide) (by decide) (by decide) with done|⟨j,b,z',hi,reply,resp,q⟩
  · exact .inl done
  rcases reply.closeAfterPoll p run point enter resp with done|⟨m,u,le,last,post,out⟩
  · exact .inl done
  exact .inr ⟨m,u,z',by omega,last,pre.join (q.join post),resp.same,out⟩

end

section
variable {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket}
    {s root : Slot.CPU} {pad : Word} {prior : Seed}

theorem JournalLinked.netConnectPath (h : JournalLinked start r k n t cfg (netConnect z prior) s)
    (p : Horizon r k t) (run : Simulates r k t) (view : ViewAt r k t)
    (dispatch : Dispatches r k t) (tx : JournalSendSegment)
    (opening : Poll.JournalOpeningCall r k t cfg) (entry : Fr s 0x2a3 41 [pcAt 0x1568])
    (room : globalEnd+328 ≤ (stackPtr s).toNat) (idle : z.phase = .idle)
    (data : ConnectionData s cfg z) :
    JournalCut r start t ∨ (∃ m u z' seed, n < m ∧ JournalLinked start r k m t cfg z' u ∧
      NoSend r (k+n) (k+m) ∧ JournalConnectBack r (k+m) s u cfg z' ∧ Poll.Preserved (netConnect z seed) z') := by
  rcases h.connectStart p run view dispatch entry room idle data with
    done|⟨i,a,seed,lt,here,pre,back|⟨pad,point⟩⟩
  · exact .inl done
  · exact .inr ⟨i,a,netConnect z seed,seed,lt,here,pre,back,.refl _⟩
  rcases here.pollingLoop
      (go := fun u y => ConnectPoint s u pad cfg y 0x36c)
      (stop := fun m u y => JournalConnectBack r (k+m) s u cfg y) point
      (fun link atU => link.connectIteration p run view dispatch tx opening atU) with
    done|⟨m,u,z',hi,last,post,same,exit⟩
  · exact .inl done
  exact .inr ⟨m,u,z',seed,by omega,last,pre.join post,exit,same⟩

theorem JournalLinked.drainPath (h : JournalLinked start r k n t cfg z s)
    (p : Horizon r k t) (run : Simulates r k t) (view : ViewAt r k t)
    (dispatch : Dispatches r k t) (tx : JournalSendSegment)
    (online : Poll.JournalOnlineCall r k t cfg)
    (atS : ClosePoint root s pad cfg z 0xbea ∨ ClosePoint root s pad cfg z 0xbd7) :
    JournalCut r start t ∨ (∃ m u z', JournalClosed start r k n m t cfg z' root u ∧ Poll.Preserved z z') := by
  rcases atS with ready|point
  · rcases h.closePublish p run view dispatch tx ready with done|out
    · exact .inl done
    exact .inr out
  rcases h.pollingLoop
      (go := fun u y => ClosePoint root u pad cfg y 0xbd7)
      (stop := fun _ u y => ClosePoint root u pad cfg y 0xbea) point
      (fun link atU => link.closeIteration p run view dispatch online atU) with
    done|⟨l,v,y,lt,here,pre,same,ready⟩
  · exact .inl done
  rcases here.closePublish p run view dispatch tx ready with done|⟨m,u,z',last,post⟩
  · exact .inl done
  exact .inr ⟨m,u,z',last.before (Nat.le_of_lt lt) pre,same.trans post⟩

theorem JournalLinked.netClosePath (h : JournalLinked start r k n t cfg z s)
    (p : Horizon r k t) (run : Simulates r k t) (view : ViewAt r k t)
    (dispatch : Dispatches r k t) (tx : JournalSendSegment)
    (online : Poll.JournalOnlineCall r k t cfg)
    (entry : Fr s 0xba6 39 [pcAt 0x1878]) (room : globalEnd+312 ≤ (stackPtr s).toNat)
    (wait : CloseWait s cfg z) :
    JournalCut r start t ∨ (∃ m u z', n < m ∧ JournalLinked start r k m t cfg z' u ∧
      NoSend r (k+n) (k+m) ∧ CloseBack s u cfg z z') := by
  rcases h.closeStart p run view dispatch entry room wait with
    done|dead|⟨l,v,pad,lt,here,pre,point⟩
  · exact .inl done
  · exact .inr dead
  rcases here.drainPath p run view dispatch tx online point with done|⟨m,u,y,last,same⟩
  · exact .inl done
  exact .inr ⟨m,u,netClose y,(last.before (Nat.le_of_lt lt) pre).returned h entry wait.phase same⟩

end

end JobChannel.HTTPS.Agent.ServiceElf.Transport
