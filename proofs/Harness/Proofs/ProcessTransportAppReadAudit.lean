import Harness.Proofs.ProcessTransportAppReadOnline
import Harness.Proofs.ProcessTransportAppReadJournal
import Harness.Proofs.ProcessTransportCursorJournalCalls
import Harness.Proofs.ProcessTransportCursorJournalWalk
import Harness.Proofs.ProcessAppSendQuiet
import Harness.Proofs.Guarantees.ReplyHistoryJournalClock
import Harness.Proofs.Guarantees.AuthorizeJournal

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

structure Audit (r : KernelRun) (k t : Nat) : Prop extends Run r k t where
  clock : JournalClock
  step : AppSend.JournalStep
  online : JournalOnlineCalls

variable {r : KernelRun} {k n m t i j a b : Nat} {s x u root : Slot.CPU}
    {vs : List CoreTransfer.Word} {bs : Bytes} {cfg : FilterConfig} {z : Socket} {peer : Peer}

theorem restart (h : JournalSession a r k n t cfg z peer s) :
    JournalSession (k+n) r k n t cfg z peer s :=
  ⟨⟨h.link.toBoundary,h.link.reach,h.link.bound,fun _ lo hi => by omega,.empty⟩,h.online,h.network⟩

theorem Audit.keep (w : Audit r k t) (h : JournalSession a r k n t cfg z peer s)
    (link : JournalLinked b r k m t cfg z u) (same : SameTransport s u) :
    JournalSession b r k m t cfg z peer u :=
  ⟨link,h.online,h.network.preserve link.reach same (.backed (link.backed w.view))⟩

theorem Audit.walk (w : Audit r k t) (h : JournalSession a r k n t cfg z peer s)
    (path : AppSend.CleanWalk s u) (same : SameTransport s u) :
    JournalCut r a t ∨ ∃ m, n ≤ m ∧ JournalSession a r k m t cfg z peer u := by
  rcases AppSend.journalWalkOfStep w.step h.link w.horizon w.view w.forms path
      with done | ⟨m,le,link,_⟩
  · exact .inl done
  exact .inr ⟨m,le,w.keep h link same⟩

theorem Audit.timer (w : Audit r k t) (h : JournalSession a r k n t cfg z peer s)
    (q : Point s i 6 vs) (call : Pushed s x 0x164 (pcAt j)) (edge : ServiceStep s x)
    (target : (pcAt j).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt j) := by decide) (ok : ClockTarget j := by decide) :
    JournalCut r a t ∨ ∃ m u, n < m ∧ JournalSession a r k m t cfg z peer u ∧
      Point u j 6 vs ∧ Stable (physicalEnv r k t) s u ∧ serviceArrival r (k+m-1) j = true := by
  rcases w.clock (d := 0) h.link w.horizon w.view w.forms q.toFrame call edge target safe ok
      with done | ⟨m,c,d,u,value,lt,link,⟨tick,eq,hit⟩,_,_,_,back⟩
  · exact .inl done
  have lo : globalEnd ≤ (stackPtr s).toNat-48 := by have := q.high; omega
  have same := SameTransport.above back.delta (Nat.le_trans (by decide) lo)
  have change := Delta.stack back.delta lo (Nat.le_refl _)
  exact .inr ⟨m,u,lt,w.keep h link same,q.after change back.frame.ready back.frame.rip back.sp,
    ⟨⟨⟨_,back.path⟩,back.sp,change⟩,back.saved,flags_stack back.delta lo⟩,
    by rw [show k+m-1 = tick by omega]; exact hit⟩

theorem Audit.finish (w : Audit r k t) (h : JournalSession a r k n t cfg z peer s)
    (exit : Exit root s bs) :
    JournalCut r a t ∨ ∃ m v, n < m ∧ JournalSession a r k m t cfg z peer v ∧
      Result root v bs ∧ serviceArrival r (k+m-1) ServiceSite.takeResume = true ∧
      dword v 0 = dword s 3 := by
  obtain ⟨v,⟨b,path,_,edge⟩,same,res,copy,_⟩ := exit.finish
  rcases AppSend.journalWalkOfStep w.step h.link w.horizon w.view w.forms path
      with done | ⟨l,le,before,_⟩
  · exact .inl done
  rcases w.step before w.horizon w.view w.forms edge (by rw [res.rip]; decide)
      with done | ⟨m,lt,link,hit,_⟩
  · exact .inl done
  exact .inr ⟨m,v,by omega,w.keep h link same,res,hit _ res.rip,copy⟩

theorem Audit.invoke (w : Audit r k t) (h : JournalSession a r k n t cfg z peer s)
    (req : Request root s 0x17c7) :
    JournalCut r a t ∨ ∃ m y p d, n < m ∧ JournalSession (k+m) r k m t cfg y p d ∧
      y.prior = z.prior ∧ Resumed s d (bank root) ∧ JournalQuiet r a (k+m-1) ∧
      serviceArrival r (k+m-1) ServiceSite.readResume = true ∧ PostCalls r a (k+m) := by
  obtain ⟨q,u,call⟩ := prepare req.point req.out req.len req.space
  rcases w.walk h call.path.clean (unchanged call.path.mem) with done | ⟨l,le,hq⟩
  · exact .inl done
  rcases w.step hq.link w.horizon w.view w.forms call.edge (by rw [call.entry.rip]; decide)
      with done | ⟨o,lt,link,arrive,ip⟩
  · exact .inl done
  obtain ⟨j,rfl⟩ : ∃ j, o = j+1 := ⟨o-1,by omega⟩
  rw [show k+(j+1)-1 = k+j by omega] at arrive ip
  have session := restart (w.keep hq link call.same)
  obtain ⟨lib,outer⟩ := call.pending w.toRun (j := k+j) (by omega)
    (arrive _ call.entry.rip) ip link.toBoundary
  have top : Kernel.Spec.Machine.stackTop (_root_.Harness.Spec.ServiceSecurity.slotCpu r (k+j+1)) =
      pcAt ServiceSite.readResume := link.toBoundary.projection.top.trans call.entry.bank.top
  obtain ⟨ed,pin⟩ := w.pinned
  rcases w.online pin w.horizon w.view w.tls w.forms session call.entry.mapped lib outer with
    done | ⟨m,y,p,d,later,next,prior,back,event,calls⟩
  · exact .inl ⟨link.quiet.join done.1,link.calls.append done.2⟩
  exact .inr ⟨m,y,p,d,by omega,next,prior,call.restore back,link.quiet.join event.quiet,
    event.arrival _ top,link.calls.append calls⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
