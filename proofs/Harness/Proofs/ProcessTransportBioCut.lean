import Harness.Proofs.ProcessTransportBioIteration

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

variable {r : KernelRun} {k n m t cut : Nat} {root s : Slot.CPU}
    {cfg : FilterConfig} {z : Socket} {peer : Peer} {bs rest : Bytes}
    {vs : List Word} {ptr : Word}

def Through (r : KernelRun) (k n t : Nat) (cfg : FilterConfig) (z : Socket)
    (root : Slot.CPU) (cut : Nat) (ptr : Word) (bs rest : Bytes) : Prop :=
  WireFromTls r t ∨ ∃ m u z' peer used, n ≤ m ∧ Linked r k m t cfg z' u ∧ InsideBio r (k+n) (k+m) ∧
    SameOffer z z' ∧ Ended root u cfg z' peer cut ptr bs rest used

theorem Later.through (first : Later r k n t cfg z root cut ptr bs rest vs)
    (p : Horizon r k t) (run : Simulates r k t)
    (push : Callee r k t cfg 0xceb 0xc9f) (poll : Callee r k t cfg 0x75d 0xcbb) :
    Through r k n t cfg z root cut ptr bs rest := by
  suffices go : ∀ fuel m z', t ≤ k+m+fuel → n ≤ m → InsideBio r (k+n) (k+m) → SameOffer z z' →
      Later r k m t cfg z' root cut ptr bs rest vs →
      Through r k n t cfg z root cut ptr bs rest from
    go t n z (by omega) (Nat.le_refl _) .empty (.refl _) first
  intro fuel
  induction fuel with
  | zero =>
    intro m z' bound le prior same later
    rcases later with done | ⟨l,u,w,peer,used,ml,link,_,_,_⟩
    · exact .inl done
    · exact .inl (link.finish p.kernel p.cov p.first (by have := link.bound; omega))
  | succ fuel ih =>
    intro m z' bound le prior same later
    rcases later with done | ⟨l,u,w,peer,used,ml,link,q,preserve,exit|⟨lt,check⟩⟩
    · exact .inl done
    · exact .inr ⟨l,u,w,peer,used,Nat.le_trans le ml,link,prior.join q,same.trans preserve,exit⟩
    · exact ih l w (by omega) (Nat.le_trans le ml) (prior.join q) (same.trans preserve)
        (check.iterate link p run push poll)

theorem Sending.through (h : Sending s cfg z peer cut ptr bs rest 0)
    (frame : Launch.Machine.Frame s 0xc22 43 (pcAt 0x166c :: vs))
    (below : (stackPtr s).toNat ≤ cut)
    (pointer : gpr s 7 = ptr) (len : (gpr s 6).toNat = bs.length)
    (link : Linked r k n t cfg z s) (p : Horizon r k t) (run : Simulates r k t)
    (push : Callee r k t cfg 0xceb 0xc9f) (poll : Callee r k t cfg 0x75d 0xcbb) :
    Through r k n t cfg z s cut ptr bs rest := by
  rcases h.beginAt (l := 0) frame below pointer len link p run with
    done | ⟨m,u,le,next,q,exit|head⟩
  · exact .inl done
  · exact .inr ⟨m,u,z,peer,0,le,next,q,.refl _,exit⟩
  · exact ((head.iterate next p run push).earlier le q).through p run push poll

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
