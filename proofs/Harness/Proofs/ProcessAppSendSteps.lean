import Harness.Proofs.ProcessAppSendActive

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend

open Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ServiceObservable (arrival_iff serviceUser_iff)
open QueueProof (Unsent)
open JobChannel.Startup (pcAt)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {j k n m t : Nat} {cfg : FilterConfig} {z : Socket} {s u : Slot.CPU}

private theorem delayed (gap : Away r.state 0 j (j+2)) :
    Unsent r j (j+2) := by
  constructor
  · intro i lo hi
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨pre,post,_⟩ := arrival_iff.mp bad
    by_cases eq : i = j
    · exact gap (i+1) (by omega) (by omega) (serviceUser_iff.mp post)
    · exact gap i (by omega) hi (serviceUser_iff.mp pre)

theorem retry (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t) (edge : ServiceStep s u) :
    WireFromTls r t ∨ ∃ m, n ≤ m ∧ k+m < t ∧ Linked r k m t cfg z s ∧
      Boundary r (k+m+1) u ∧ Unsent r (k+n) (k+m) := by
  suffices go : ∀ fuel l : Nat, n ≤ l → t ≤ k+l+fuel → Linked r k l t cfg z s →
      Unsent r (k+n) (k+l) → WireFromTls r t ∨ ∃ m, n ≤ m ∧ k+m < t ∧
      Linked r k m t cfg z s ∧ Boundary r (k+m+1) u ∧ Unsent r (k+n) (k+m) from
    go t n (Nat.le_refl _) (by omega) h .empty
  intro fuel
  induction fuel with
  | zero =>
    intro l _ bound link _
    exact .inl (link.finish p.kernel p.cov p.first (by have := link.bound; omega))
  | succ fuel ih =>
    intro l lo bound link prior
    by_cases lt : k+l < t
    · rcases p.advance view forms edge (j := k+l) (by omega) lt link.toBoundary
        with step | ⟨miss,⟨gap,_⟩ | ⟨le,i⟩⟩
      · exact .inr ⟨l,lo,lt,link,step,prior⟩
      · exact .inl (link.toAtCut.parked p.kernel p.cov p.first link.bound link.user gap
          (fun call => False.elim (miss call)))
      · have next := link.interrupt (m := l+2) p.frames i.next le rfl miss i.regs i.flags i.mem i.clear
        exact ih (l+2) (by omega) (by omega) next (prior.join (delayed i.next.away))
    · exact .inl (link.finish p.kernel p.cov p.first (by have := link.bound; omega))

theorem retire (h : Linked r k m t cfg z s) (p : Horizon r k t)
    (lt : k+m < t) (dest : Boundary r (k+m+1) u)
    (connect : u.RIP ≠ pcAt 0x2a3) (send : u.RIP ≠ pcAt 0x1630) :
    Linked r k (m+1) t cfg z u ∧ Unsent r (k+m) (k+m+1) := by
  have miss : serviceArrival r (k+m) ServiceSite.sendBlock = false :=
    Bool.eq_false_iff.mpr fun bad => send (dest.agree.regs.rip.trans (arrival_iff.mp bad).2.2)
  have quiet : Quiet r (k+m) := by
    constructor
    · exact Bool.eq_false_iff.mpr fun bad =>
        connect (dest.agree.regs.rip.trans (arrival_iff.mp bad).2.2)
    · rw [callbackEntry,miss,Bool.false_and]
  refine ⟨⟨dest,⟨h.toRecorded.quiet quiet,(sameAtUser p.frames lt h.user.1).trans h.frames⟩,lt⟩,⟨?_⟩⟩
  · intro i lo hi
    obtain rfl : i = k+m := by omega
    exact miss

theorem unsentStep : UnsentStep := by
  intro r k n t cfg z s u h p view forms edge _ connect send
  rcases retry h p view forms edge with done | ⟨m,le,lt,link,dest,prior⟩
  · exact .inl done
  obtain ⟨next,one⟩ := retire link p lt dest connect send
  refine .inr ⟨m,le,link,next,prior.join one,?_,link.agree.regs.rip.symm⟩
  intro i eq
  exact arrival_iff.mpr ⟨serviceUser_iff.mpr link.user,serviceUser_iff.mpr dest.user,
    dest.agree.regs.rip.symm.trans eq⟩

theorem unsentWalk : UnsentWalk := by
  intro r k n t cfg z s u h p view forms walk src
  induction walk generalizing n with
  | nil => exact .inr ⟨n,Nat.le_refl _,h,.empty,fun _ => rfl⟩
  | cons edge site _ ih =>
    rcases unsentStep h p view forms edge src site.1 site.2.1 with done | ⟨m,le,_,next,prior,_⟩
    · exact .inl done
    rcases ih next site.openAt with done | ⟨l,later,last,tail,_⟩
    · exact .inl done
    exact .inr ⟨l,by omega,last,prior.join tail,fun eq => False.elim (by omega)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
