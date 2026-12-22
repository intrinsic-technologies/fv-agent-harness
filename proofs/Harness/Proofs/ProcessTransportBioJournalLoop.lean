import Harness.Proofs.ProcessTransportBioCut
import Harness.Proofs.ProcessTransportBioPush
import Harness.Proofs.ProcessTransportBioPoll
import Harness.Proofs.ProcessTransportCursorJournalCut
import Harness.Proofs.ProcessTransportCursorJournalWalk

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {start k l n m t cut used : Nat} {r : KernelRun} {root s : Slot.CPU}
    {cfg : FilterConfig} {z z' : Socket} {peer : Peer} {bs rest : Bytes}
    {vs : List Word} {ptr : Word}

theorem Sending.journalBeginAt (h : Sending s cfg z peer cut ptr bs rest 0)
    (frame : Launch.Machine.Frame s 0xc22 (l+43) (pcAt 0x166c :: vs))
    (below : (stackPtr s).toNat ≤ cut)
    (pointer : gpr s 7 = ptr) (len : (gpr s 6).toNat = bs.length)
    (link : JournalLinked start r k n t cfg z s) (p : Horizon r k t) (run : Simulates r k t) :
    JournalCut r start t ∨ ∃ m u, n ≤ m ∧ JournalLinked start r k m t cfg z u ∧ NoSend r (k+n) (k+m) ∧
      (Ended s u cfg z peer cut ptr bs rest 0 ∨ Head s u cfg z peer cut ptr bs rest 0 (l+36) vs) := by
  obtain ⟨u,w,result⟩ := h.start (n := l+36) frame below pointer len
  have target : JournalTarget u.RIP := by
    rcases result with early | head
    · rw [early.out.rip,frame.bank.top]; decide
    · rw [head.work.here.ip]; decide
  rcases link.walkQuiet p run w target with done | ⟨m,le,next,q⟩
  · exact .inl done
  · exact .inr ⟨m,u,le,next,q,result.imp_left Early.ended⟩

theorem Head.journalPushAt (h : Head root s cfg z peer cut ptr bs rest used (l+36) vs)
    (link : JournalLinked start r k n t cfg z s) (p : Horizon r k t) (run : Simulates r k t) :
    let len := count used bs.length z.q.buf.length
    let next := xportSend z len
    JournalCut r start t ∨ ∃ m a b, n < m ∧ JournalLinked start r k m t cfg next b ∧ NoSend r (k+n) (k+m) ∧
      BeforePush root a cfg next peer cut ptr bs rest used len (l+36) vs ∧
      Called a b cfg next peer cut ptr bs rest (used+len) (l+35) 0xceb 0xc9f := by
  let len := count used bs.length z.q.buf.length
  obtain ⟨a,w,before⟩ := h.enqueue (k := l+34)
  rcases link.walkQuiet p run w (by rw [before.work.here.ip]; decide) with done | ⟨m,le,atStore,q⟩
  · exact .inl done
  have moved : JournalLinked start r k m t cfg (xportSend z len) a :=
    atStore.model before.state.pending.reach
  obtain ⟨b,call⟩ := before.call (k := l)
  rcases moved.stepQuiet p run call.cert (by rw [call.frame.rip]; decide) with done | ⟨j,lt,out,last⟩
  · exact .inl done
  · exact .inr ⟨j,a,b,Nat.lt_of_le_of_lt le lt,out,q.join last,before,call⟩

theorem Checking.journalPollAt (h : Checking root s cfg z peer cut ptr bs rest used (l+36) vs 0xcb6)
    (link : JournalLinked start r k n t cfg z s) (p : Horizon r k t) (run : Simulates r k t) :
    JournalCut r start t ∨ ∃ m b, n < m ∧ JournalLinked start r k m t cfg z b ∧ NoSend r (k+n) (k+m) ∧
      Called s b cfg z peer cut ptr bs rest used (l+35) 0x75d 0xcbb := by
  obtain ⟨b,call⟩ := h.call
  rcases link.stepQuiet p run call.cert (by rw [call.frame.rip]; decide) with done | ⟨j,lt,out,last⟩
  · exact .inl done
  · exact .inr ⟨j,b,lt,out,last,call⟩

def JournalCallee (start : Nat) (r : KernelRun) (k t : Nat) (cfg : FilterConfig) (entry retPc : Nat) : Prop :=
  ∀ {a b : Slot.CPU} {n : Nat} {z : Socket} {peer : Peer} {cut : Nat}
    {ptr : Word} {bs rest : Bytes} {used : Nat},
    Called a b cfg z peer cut ptr bs rest used 35 entry retPc →
    JournalLinked start r k n t cfg z b →
    JournalCut r start t ∨ ∃ m u z' peer', n ≤ m ∧ JournalLinked start r k m t cfg z' u ∧ NoSend r (k+n) (k+m) ∧
      SameOffer z z' ∧ Resumed a u cfg z' peer' cut ptr bs rest used retPc

def JournalLater (start : Nat) (r : KernelRun) (k n t : Nat) (cfg : FilterConfig) (z : Socket) (root : Slot.CPU)
    (cut : Nat) (ptr : Word) (bs rest : Bytes) (vs : List Word) : Prop :=
  JournalCut r start t ∨ ∃ m s z' peer used, n ≤ m ∧ JournalLinked start r k m t cfg z' s ∧ NoSend r (k+n) (k+m) ∧
    SameOffer z z' ∧
    (Ended root s cfg z' peer cut ptr bs rest used ∨
      (n < m ∧ Checking root s cfg z' peer cut ptr bs rest used 36 vs 0xca6))

theorem JournalLater.earlier (h : JournalLater start r k m t cfg z root cut ptr bs rest vs) (le : n ≤ m)
    (prior : NoSend r (k+n) (k+m)) :
    JournalLater start r k n t cfg z root cut ptr bs rest vs := by
  rcases h with done | ⟨l,s,z',p,u,ml,link,quiet,same,stop|⟨lt,next⟩⟩
  · exact .inl done
  · exact .inr ⟨l,s,z',p,u,Nat.le_trans le ml,link,prior.join quiet,same,.inl stop⟩
  · exact .inr ⟨l,s,z',p,u,Nat.le_trans le ml,link,prior.join quiet,same,.inr ⟨Nat.lt_of_le_of_lt le lt,next⟩⟩

theorem journalLaterOfWalk {u : Slot.CPU} (p : Horizon r k t) (run : Simulates r k t)
    (link : JournalLinked start r k m t cfg z' s) (lt : n < m) (prior : NoSend r (k+n) (k+m)) (same : SameOffer z z')
    (top : stackTop root = pcAt 0x166c) (w : CertWalk s u)
    (result : Ended root u cfg z' peer cut ptr bs rest used ∨
      Checking root u cfg z' peer cut ptr bs rest used 36 vs 0xca6) :
    JournalLater start r k n t cfg z root cut ptr bs rest vs := by
  have target : JournalTarget u.RIP := by
    rcases result with exit | more
    · rw [exit.out.rip,top]; decide
    · rw [more.work.here.ip]; decide
  rcases link.walkQuiet p run w target with done | ⟨l,le,next,q⟩
  · exact .inl done
  have later := Nat.lt_of_lt_of_le lt le
  exact .inr ⟨l,u,z',peer,used,Nat.le_of_lt later,next,prior.join q,same,
    result.imp_right (fun ok => ⟨later,ok⟩)⟩

theorem Head.journalIterate (h : Head root s cfg z peer cut ptr bs rest used 36 vs)
    (link : JournalLinked start r k n t cfg z s) (p : Horizon r k t) (run : Simulates r k t)
    (push : JournalCallee start r k t cfg 0xceb 0xc9f) :
    JournalLater start r k n t cfg z root cut ptr bs rest vs := by
  rcases h.journalPushAt (l := 0) link p run with done | ⟨l,a,b,lt,next,q,before,call⟩
  · exact .inl done
  rcases push call next with done | ⟨m,u,z',peer',le,back,q2,same,resume⟩
  · exact .inl done
  obtain ⟨v,w,result⟩ := before.resume resume
  exact journalLaterOfWalk p run back (Nat.lt_of_lt_of_le lt le) (q.join q2)
    ((SameOffer.copy z _).trans same) h.work.top w result

theorem Checking.journalPoll (h : Checking root s cfg z peer cut ptr bs rest used 36 vs 0xcb6)
    (link : JournalLinked start r k n t cfg z s) (p : Horizon r k t) (run : Simulates r k t)
    (poll : JournalCallee start r k t cfg 0x75d 0xcbb) :
    JournalLater start r k n t cfg z root cut ptr bs rest vs := by
  rcases h.journalPollAt (l := 0) link p run with done | ⟨l,b,lt,next,q,call⟩
  · exact .inl done
  rcases poll call next with done | ⟨m,u,z',peer',le,back,q2,same,resume⟩
  · exact .inl done
  obtain ⟨v,w,result⟩ := h.resume resume
  exact journalLaterOfWalk p run back (Nat.lt_of_lt_of_le lt le) (q.join q2) same h.work.top w result

theorem Checking.journalIterate (h : Checking root s cfg z peer cut ptr bs rest used 36 vs 0xca6)
    (link : JournalLinked start r k n t cfg z s) (p : Horizon r k t) (run : Simulates r k t)
    (push : JournalCallee start r k t cfg 0xceb 0xc9f) (poll : JournalCallee start r k t cfg 0x75d 0xcbb) :
    JournalLater start r k n t cfg z root cut ptr bs rest vs := by
  obtain ⟨a,w,choice⟩ := h.branch
  have target : JournalTarget a.RIP := by
    rcases choice with ⟨_,full⟩ | ⟨_,more⟩ | out
    · rw [full.work.here.ip]; decide
    · rw [more.work.here.ip]; decide
    · rw [out.out.rip,h.work.top]; decide
  rcases link.walkQuiet p run w target with done | ⟨m,le,next,q⟩
  · exact .inl done
  rcases choice with ⟨_,full⟩ | ⟨_,more⟩ | out
  · exact (full.journalPoll next p run poll).earlier le q
  · exact (more.journalIterate next p run push).earlier le q
  · exact .inr ⟨m,a,z,peer,used,le,next,q,.refl _,.inl out⟩

def JournalThrough (start : Nat) (r : KernelRun) (k n t : Nat) (cfg : FilterConfig) (z : Socket)
    (root : Slot.CPU) (cut : Nat) (ptr : Word) (bs rest : Bytes) : Prop :=
  JournalCut r start t ∨ ∃ m u z' peer used, n ≤ m ∧ JournalLinked start r k m t cfg z' u ∧ NoSend r (k+n) (k+m) ∧
    SameOffer z z' ∧ Ended root u cfg z' peer cut ptr bs rest used

theorem JournalLater.journalThrough (first : JournalLater start r k n t cfg z root cut ptr bs rest vs)
    (p : Horizon r k t) (run : Simulates r k t)
    (push : JournalCallee start r k t cfg 0xceb 0xc9f) (poll : JournalCallee start r k t cfg 0x75d 0xcbb) :
    JournalThrough start r k n t cfg z root cut ptr bs rest := by
  suffices go : ∀ fuel m z', t ≤ k+m+fuel → n ≤ m → NoSend r (k+n) (k+m) → SameOffer z z' →
      JournalLater start r k m t cfg z' root cut ptr bs rest vs →
      JournalThrough start r k n t cfg z root cut ptr bs rest from
    go t n z (by omega) (Nat.le_refl _) .empty (.refl _) first
  intro fuel
  induction fuel with
  | zero =>
    intro m z' bound le prior same later
    rcases later with done | ⟨l,u,w,peer,used,ml,link,_,_,_⟩
    · exact .inl done
    · have eq : k+l = t := by have := link.bound; omega
      exact .inl (link.finishCut eq)
  | succ fuel ih =>
    intro m z' bound le prior same later
    rcases later with done | ⟨l,u,w,peer,used,ml,link,q,preserve,exit|⟨lt,check⟩⟩
    · exact .inl done
    · exact .inr ⟨l,u,w,peer,used,Nat.le_trans le ml,link,prior.join q,same.trans preserve,exit⟩
    · exact ih l w (by omega) (Nat.le_trans le ml) (prior.join q) (same.trans preserve)
        (check.journalIterate link p run push poll)

theorem Sending.journalThrough (h : Sending s cfg z peer cut ptr bs rest 0)
    (frame : Launch.Machine.Frame s 0xc22 43 (pcAt 0x166c :: vs))
    (below : (stackPtr s).toNat ≤ cut)
    (pointer : gpr s 7 = ptr) (len : (gpr s 6).toNat = bs.length)
    (link : JournalLinked start r k n t cfg z s) (p : Horizon r k t) (run : Simulates r k t)
    (push : JournalCallee start r k t cfg 0xceb 0xc9f) (poll : JournalCallee start r k t cfg 0x75d 0xcbb) :
    JournalThrough start r k n t cfg z s cut ptr bs rest := by
  rcases h.journalBeginAt (l := 0) frame below pointer len link p run with
    done | ⟨m,u,le,next,q,exit|head⟩
  · exact .inl done
  · exact .inr ⟨m,u,z,peer,0,le,next,q,.refl _,exit⟩
  · exact ((head.journalIterate next p run push).earlier le q).journalThrough p run push poll

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
