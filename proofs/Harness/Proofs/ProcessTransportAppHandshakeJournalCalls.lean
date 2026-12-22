import Harness.Proofs.ProcessTransportAppHandshakeJournalSteps
import Harness.Proofs.ProcessTransportAppHandshakeSample
import Harness.Proofs.ProcessTransportCursorJournalCalls
import Harness.Proofs.Guarantees.TlsJournalReturn

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSecurity (SetupOp)
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {start k n m t i j : Nat} {cfg : FilterConfig} {z : Socket}
    {s a u : Slot.CPU} {op : SetupOp} {ed : JobChannel.Controller.Edition}

private theorem combine (first : JournalQuiet r start n) (second : JournalQuiet r n m) :
    JournalQuiet r start m := by
  intro d lo hi
  rcases Nat.lt_or_ge d n with lt | le
  · exact first d lo lt
  exact second d le hi

private theorem restart (h : RecordedSession start r k t cfg n z s) :
    ∃ peer, JournalSession (k+n) r k n t cfg z peer s := by
  obtain ⟨peer,q⟩ := h
  exact ⟨peer,⟨q.link.toBoundary,q.link.reach,q.link.bound,fun _ lo hi => by omega,
    .empty⟩,q.online,q.network⟩

theorem RecordedSession.invoke (h : RecordedSession start r k t cfg n z s)
    (c : Call s a u i j op) (walk : AppSend.JournalWalk) (step : AppSend.JournalStep)
    (invoke : JournalOnlineCalls) (pin : PinnedRun r ed) (p : Horizon r k t) (view : ViewAt r k t)
    (lib : TlsLibraryContractAt r t) (key : Main.bootKey r k ≠ none) (forms : ExecutesForms r t) :
    (JournalQuiet r start t ∧ PostCallsExit r start t) ∨
    ∃ m y v, n < m ∧ RecordedSession start r k t cfg m y v ∧ LibraryReturn op.fn u v ∧
      (op.success v → tlsSetupBefore r (k+m+1) (k+n) [op]) := by
  rcases h.move walk p view forms c.move.clean c.stable.1 with cut | ⟨l,le,pre⟩
  · exact .inl cut
  have safe : AppSend.QuietSite u.RIP := by rw [c.push.rip]; exact c.dest
  rcases step pre.link p view forms c.step safe with cut | ⟨d,ld,after,hit,ip⟩
  · exact .inl ⟨cut.1,.ofLive cut.2⟩
  cases d with
  | zero => omega
  | succ d =>
    have lt : k+d < t := after.bound
    have entry : serviceArrival r (k+d) op.fn.pc = true := by
      have arrival := hit op.fn.pc c.push.rip
      rw [show k+(d+1)-1 = k+d by omega] at arrival
      exact arrival
    rw [show k+(d+1)-1 = k+d by omega] at ip
    obtain ⟨inside,outer⟩ := c.enter p key (Nat.le_add_right k d) lt after.toBoundary entry ip
    obtain ⟨peer,session⟩ := restart (pre.preserve view after c.stable.2)
    rcases invoke (n := d) pin p view lib forms session
        (c.point.toPoint.push c.push).1.mapped inside outer with
      cut | ⟨m,y,q,v,dm,last,_,ret,resume,calls⟩
    · exact .inl ⟨combine after.quiet cut.1,.ofLive (after.calls.append cut.2)⟩
    have top := c.top (n := k+d+1) after.toBoundary
    have back := resume.other outer
      (by rw [top]; exact c.resumeSite.2.2.2.2.1)
      (by rw [top]; exact c.resumeSite.2.2.2.2.2.1)
    have stop : k+m-1+1 = k+m := by omega
    rw [stop] at back
    have link : JournalLinked start r k m t cfg y v :=
      ⟨last.link.toBoundary,last.link.reach,last.link.bound,combine after.quiet back,
        after.calls.append calls⟩
    refine .inr ⟨m,y,v,by omega,⟨q,link,last.online,last.network⟩,ret,?_⟩
    intro ok
    have atV : Boundary r (k+m-1+1) v := by rw [stop]; exact link.toBoundary
    have seen := c.observed (l := k+n) (by omega) resume.later after.toBoundary atV entry
      resume.before ret ok
    rw [stop] at seen
    exact seen

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
