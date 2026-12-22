import Harness.Proofs.ProcessTransportBioPhysical
import Harness.Proofs.ProcessTransportBioBack

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k n m t cut used : Nat} {root s : Slot.CPU}
    {cfg : FilterConfig} {z z' z'' : Socket} {peer : Peer} {bs rest : Bytes}
    {vs : List Word} {ptr : Word}

structure SameOffer (z z' : Socket) : Prop where
  seed : z'.seed = z.seed
  prior : z'.prior = z.prior
  input : z'.input = z.input

theorem SameOffer.refl (z : Socket) : SameOffer z z := ⟨rfl,rfl,rfl⟩

theorem SameOffer.trans (h : SameOffer z z') (u : SameOffer z' z'') : SameOffer z z'' :=
  ⟨u.seed.trans h.seed,u.prior.trans h.prior,u.input.trans h.input⟩

theorem SameOffer.copy (z : Socket) (len : Nat) : SameOffer z (xportSend z len) :=
  ⟨rfl,rfl,rfl⟩

def Callee (r : KernelRun) (k t : Nat) (cfg : FilterConfig) (entry retPc : Nat) : Prop :=
  ∀ {a b : Slot.CPU} {n : Nat} {z : Socket} {peer : Peer} {cut : Nat}
    {ptr : Word} {bs rest : Bytes} {used : Nat},
    Called a b cfg z peer cut ptr bs rest used 35 entry retPc →
    Linked r k n t cfg z b →
    WireFromTls r t ∨ ∃ m u z' peer', n ≤ m ∧ Linked r k m t cfg z' u ∧ InsideBio r (k+n) (k+m) ∧
      SameOffer z z' ∧ Resumed a u cfg z' peer' cut ptr bs rest used retPc

def Later (r : KernelRun) (k n t : Nat) (cfg : FilterConfig) (z : Socket) (root : Slot.CPU)
    (cut : Nat) (ptr : Word) (bs rest : Bytes) (vs : List Word) : Prop :=
  WireFromTls r t ∨ ∃ m s z' peer used, n ≤ m ∧ Linked r k m t cfg z' s ∧ InsideBio r (k+n) (k+m) ∧
    SameOffer z z' ∧
    (Ended root s cfg z' peer cut ptr bs rest used ∨
      (n < m ∧ Checking root s cfg z' peer cut ptr bs rest used 36 vs 0xca6))

theorem Later.earlier (h : Later r k m t cfg z root cut ptr bs rest vs) (le : n ≤ m)
    (prior : InsideBio r (k+n) (k+m)) :
    Later r k n t cfg z root cut ptr bs rest vs := by
  rcases h with done | ⟨l,s,z',p,u,ml,link,quiet,same,stop|⟨lt,next⟩⟩
  · exact .inl done
  · exact .inr ⟨l,s,z',p,u,Nat.le_trans le ml,link,prior.join quiet,same,.inl stop⟩
  · exact .inr ⟨l,s,z',p,u,Nat.le_trans le ml,link,prior.join quiet,same,.inr ⟨Nat.lt_of_le_of_lt le lt,next⟩⟩

theorem laterOfWalk {u : Slot.CPU} (p : Horizon r k t) (run : Simulates r k t)
    (link : Linked r k m t cfg z' s) (lt : n < m) (prior : InsideBio r (k+n) (k+m)) (same : SameOffer z z')
    (w : CertWalk s u)
    (result : Ended root u cfg z' peer cut ptr bs rest used ∨
      Checking root u cfg z' peer cut ptr bs rest used 36 vs 0xca6) :
    Later r k n t cfg z root cut ptr bs rest vs := by
  rcases link.walkBio p run w with done | ⟨l,le,next,q⟩
  · exact .inl done
  have later := Nat.lt_of_lt_of_le lt le
  exact .inr ⟨l,u,z',peer,used,Nat.le_of_lt later,next,prior.join q,same,
    result.imp_right (fun ok => ⟨later,ok⟩)⟩

theorem Head.iterate (h : Head root s cfg z peer cut ptr bs rest used 36 vs)
    (link : Linked r k n t cfg z s) (p : Horizon r k t) (run : Simulates r k t)
    (push : Callee r k t cfg 0xceb 0xc9f) :
    Later r k n t cfg z root cut ptr bs rest vs := by
  rcases h.pushAt (l := 0) link p run with done | ⟨l,a,b,lt,next,q,before,call⟩
  · exact .inl done
  rcases push call next with done | ⟨m,u,z',peer',le,back,q2,same,resume⟩
  · exact .inl done
  obtain ⟨v,w,result⟩ := before.resume resume
  exact laterOfWalk p run back (Nat.lt_of_lt_of_le lt le) (q.join q2)
    ((SameOffer.copy z _).trans same) w result

theorem Checking.poll (h : Checking root s cfg z peer cut ptr bs rest used 36 vs 0xcb6)
    (link : Linked r k n t cfg z s) (p : Horizon r k t) (run : Simulates r k t)
    (poll : Callee r k t cfg 0x75d 0xcbb) :
    Later r k n t cfg z root cut ptr bs rest vs := by
  rcases h.pollAt (l := 0) link p run with done | ⟨l,b,lt,next,q,call⟩
  · exact .inl done
  rcases poll call next with done | ⟨m,u,z',peer',le,back,q2,same,resume⟩
  · exact .inl done
  obtain ⟨v,w,result⟩ := h.resume resume
  exact laterOfWalk p run back (Nat.lt_of_lt_of_le lt le) (q.join q2) same w result

theorem Checking.iterate (h : Checking root s cfg z peer cut ptr bs rest used 36 vs 0xca6)
    (link : Linked r k n t cfg z s) (p : Horizon r k t) (run : Simulates r k t)
    (push : Callee r k t cfg 0xceb 0xc9f) (poll : Callee r k t cfg 0x75d 0xcbb) :
    Later r k n t cfg z root cut ptr bs rest vs := by
  obtain ⟨a,w,choice⟩ := h.branch
  rcases link.walkBio p run w with done | ⟨m,le,next,q⟩
  · exact .inl done
  rcases choice with ⟨_,full⟩ | ⟨_,more⟩ | out
  · exact (full.poll next p run poll).earlier le q
  · exact (more.iterate next p run push).earlier le q
  · exact .inr ⟨m,a,z,peer,used,le,next,q,.refl _,.inl out⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
