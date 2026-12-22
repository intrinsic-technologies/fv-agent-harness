import Harness.Proofs.ProcessTransportAppHandshakeJournal
import Harness.Proofs.ProcessTransportAppHandshakeReturn
import Harness.Proofs.ProcessTransportAppHandshakeOnline
import Harness.Proofs.ProcessAppSendQuiet
import Harness.Proofs.Guarantees.ReplyHistoryJournalClock

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.PacketFilter Kernel.Spec.PageTable
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open _root_.Harness.Proofs.KernelSupport.LifterPaging (mapped_read)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {start k n m t : Nat} {cfg : FilterConfig} {z : Socket}
    {s u v : Slot.CPU}

def RecordedSession (start : Nat) (r : KernelRun) (k t : Nat) (cfg : FilterConfig)
    (n : Nat) (z : Socket) (s : Slot.CPU) : Prop :=
  ∃ peer, JournalSession start r k n t cfg z peer s

theorem RecordedSession.init (h : JournalLinked start r k n t cfg z s) (c : CloseWait s cfg z) :
    RecordedSession start r k t cfg n z s := by
  obtain ⟨peer,atPeer⟩ := c.peer
  exact ⟨peer,h,c.phase,c.socket,atPeer,c.route,c.access⟩

theorem RecordedSession.link (h : RecordedSession start r k t cfg n z s) :
    JournalLinked start r k n t cfg z s := by
  obtain ⟨_,session⟩ := h
  exact session.link

private theorem backed (link : JournalLinked start r k n t cfg z s)
    (view : ViewAt r k t) : Slot.Backed s.external.ram := by
  have bound := link.bound
  have live := view.backed 0 (k+n) (by omega) (by omega) link.user
  intro x valid
  have h := link.agree.bytes x.toNat valid
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at h
  have addr : (Window.view Slot.home Slot.pages).vaToPa x = some (Slot.phys x) :=
    Window.translates.mpr ⟨valid,rfl⟩
  have same := (mapped_read s.external addr).symm.trans h
  have ok := live _ (userByteAddress_in_slot (link.mapped _ valid))
  exact (congrArg Option.isSome same).trans ok

theorem RecordedSession.preserve (h : RecordedSession start r k t cfg n z s)
    (view : ViewAt r k t) (last : JournalLinked start r k m t cfg z u)
    (same : SameTransport s u) : RecordedSession start r k t cfg m z u := by
  obtain ⟨peer,session⟩ := h
  exact ⟨peer,last,session.online,
    session.network.preserve last.reach same (.backed (backed last view))⟩

theorem RecordedSession.move (h : RecordedSession start r k t cfg n z s)
    (walk : AppSend.JournalWalk) (p : Horizon r k t) (view : ViewAt r k t)
    (forms : ExecutesForms r t) (path : AppSend.CleanWalk s u) (same : SameTransport s u) :
    (JournalQuiet r start t ∧ PostCallsExit r start t) ∨
    ∃ m, n ≤ m ∧ RecordedSession start r k t cfg m z u := by
  rcases walk h.link p view forms path with cut | ⟨m,le,last,_⟩
  · exact .inl ⟨cut.1,.ofLive cut.2⟩
  exact .inr ⟨m,le,h.preserve view last same⟩

private theorem cleanBody (body : CertWalk u v) (last : AppSend.QuietSite v.RIP) :
    AppSend.CleanWalk u v := by
  induction body with
  | nil => exact .nil _
  | @cons a b c edge tail ih =>
    obtain ⟨_,_,_,_,_,_,safe⟩ := edge.certified
    have target := tail.source last.target
    have away : AppSend.BeforeClose b.RIP := by
      cases tail with
      | nil => exact last.openAt
      | cons next _ =>
        have region := next.region
        constructor
        · intro eq
          rw [eq] at region
          exact (by decide : ¬ CallbackSite (pcAt 0x1863)) region
        · intro eq
          rw [eq] at region
          exact (by decide : ¬ CallbackSite (pcAt 0x18cb)) region
    exact .cons edge.service ⟨safe.1,safe.2.1,target.1,target.2.1,target.2.2.1,
      target.2.2.2,away⟩ (ih last)

theorem RecordedSession.compare (h : RecordedSession start r k t cfg n z s)
    (walk : AppSend.JournalWalk) (p : Horizon r k t) (view : ViewAt r k t)
    (forms : ExecutesForms r t) (enter : AppSend.CleanWalk s u) (body : CertWalk u v)
    (ip : v.RIP = pcAt 0x15f0) (same : SameTransport s v) :
    (JournalQuiet r start t ∧ PostCallsExit r start t) ∨
    ∃ m, n ≤ m ∧ RecordedSession start r k t cfg m z v :=
  h.move walk p view forms (enter.join (cleanBody body (by rw [ip]; decide))) same

theorem RecordedSession.clock (h : RecordedSession start r k t cfg n z s)
    (clock : AppRead.JournalClock) (p : Horizon r k t) (view : ViewAt r k t)
    (forms : ExecutesForms r t) (q : Secure.Setup.State s 0x1587) :
    (JournalQuiet r start t ∧ PostCallsExit r start t) ∨
    ∃ m v, n < m ∧ RecordedSession start r k t cfg m z v ∧
      Secure.Setup.State v 0x158c ∧ Secure.Setup.Saved s v := by
  obtain ⟨x,c,step⟩ := clockCall q
  rcases clock (d := 2) h.link p view forms q.toFrame c step (by decide) (by decide) (by decide)
      with cut | ⟨m,a,b,v,value,lt,last,_,_,_,_,back⟩
  · exact .inl ⟨cut.1,.ofLive cut.2⟩
  obtain ⟨state,d,same⟩ := clockResume q back
  exact .inr ⟨m,v,lt,h.preserve view last same,state,d⟩

theorem journalReturn (walk : AppSend.JournalWalk) : JournalReturn := by
  intro r start k n t cfg z s root p view forms link frame low upper
  obtain ⟨v,path,atV,regs,sp,mem,result⟩ := epilogue frame low upper
  rcases walk link p view forms path with cut | ⟨m,le,last,eq⟩
  · exact .inl cut
  have moves : s.RIP ≠ v.RIP := by rw [frame.rip,atV.ip]; decide
  have lt := Nat.lt_of_le_of_ne le (fun h => moves (congrArg (fun x : Slot.CPU => x.RIP) (eq h)))
  exact .inr ⟨m,v,lt,last,atV,regs,sp,mem,result⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
