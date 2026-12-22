import Harness.Proofs.Guarantees.SegmentBoundary
import Harness.Proofs.ProcessScrubWindow
import Harness.Proofs.ProcessTransportReadDeltaAdvance
import Harness.Proofs.ProcessTransportCursorChanges

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees.ProcessView (User)
open Kernel.Spec.PacketFilter
open Kernel.Spec.Machine (gpr stackPtr stackTop)
open JobChannel.Startup (Mapped)
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign pcAt)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ProcessWire (NoBell bellStep)
open _root_.Harness.Proofs.ProcessScrub (Observed)
open _root_.Harness.Proofs.ServiceObservable (arrival_iff serviceUser_iff)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k i n m t a b j : Nat} {cfg : FilterConfig}
    {f : SecureForeign} {s u entry : Slot.CPU} {z : Socket}

namespace SegmentWire

private theorem noBell (cut : Horizon r k t) (start : User r.state a 0)
    (hi : b ≤ t) (ticks : ∀ x, a ≤ x → x < b → mbedTick r i x) : NoBell r a b := by
  intro d lo lt
  apply Classical.byContradiction
  intro ring
  obtain ⟨req,p,eq,_⟩ := bellStep cut.frames (by omega : d < t) ring
  have ord := p.request.1
  have le : a ≤ req.issue := by
    apply Nat.le_of_not_gt
    intro early
    have clash := (p.request.2.2.2.2 a early (by omega)).1
    exact (by decide : (3 : Int) ≠ 0) (start.1.symm.trans clash)
  have call := p.request.2.1
  have user : serviceUser r req.issue = true := serviceUser_iff.mpr ⟨call.1,call.2.1⟩
  have source := (ticks req.issue le (by omega)).2 user
  have send : (gpr (slotCpu r req.issue) 0).toNat = 34 := p.request.2.2.2.1
  rcases (source.2.2.1 call).2 with ⟨_,clock,_⟩ | ⟨_,entropy,_⟩
  · rw [clock] at send
    exact (by decide : (32 : BitVec 64).toNat ≠ 34) send
  · rw [entropy] at send
    exact (by decide : (33 : BitVec 64).toNat ≠ 34) send

private theorem misses (ticks : ∀ x, a ≤ x → x < b → mbedTick r i x)
    (last : mbedInsideRegion (slotCpu r b).RIP ∨ ¬ CallbackSite (slotCpu r b).RIP)
    (lo : a ≤ j) (hi : j < b) {pc : Nat} (outside : ¬ mbedInsideRegion (pcAt pc))
    (site : CallbackSite (pcAt pc)) : serviceArrival r j pc = false := by
  apply Bool.eq_false_iff.mpr
  intro arrival
  obtain ⟨_,post,ip⟩ := arrival_iff.mp arrival
  have dest : (slotCpu r (j+1)).RIP = pcAt pc := ip
  rcases Nat.lt_or_eq_of_le (show j+1 ≤ b from hi) with lt | eq
  · exact outside (dest ▸ ((ticks (j+1) (by omega) lt).2 post).1)
  · subst b
    rcases last with inside | off
    · exact outside (dest ▸ inside)
    · exact off (dest.symm ▸ site)

private theorem linkTo (cut : Horizon r k t) (start : Linked r k n t cfg z s)
    (le : n ≤ m) (bound : k+m ≤ t) (dest : Boundary r (k+m) u)
    (ticks : ∀ x, k+n ≤ x → x < k+m → mbedTick r i x)
    (last : mbedInsideRegion (slotCpu r (k+m)).RIP ∨ ¬ CallbackSite (slotCpu r (k+m)).RIP) :
    Linked r k m t cfg z u ∧ NoSend r (k+n) (k+m) := by
  have no : NoSend r (k+n) (k+m) := by
    refine ⟨fun x lo hi => misses (pc := ServiceSite.sendBlock) ticks last lo hi ?_ (by decide),?_⟩
    · unfold mbedInsideRegion mbedCode mbedPc
      decide
    · intro x lo hi user
      exact Segment.site (((ticks x lo hi).2 user).1)
  refine ⟨⟨dest,start.toAtCut.interval le ?_ (noBell cut start.user bound ticks),bound⟩,no⟩
  intro x lo hi
  have low : k+n ≤ k+x := by omega
  have high : k+x < k+m := by omega
  refine ⟨misses (pc := ServiceSite.connect) ticks last low high ?_ (by decide),?_⟩
  · unfold mbedInsideRegion mbedCode mbedPc
    decide
  · rw [callbackEntry,no.quiet _ low high,Bool.false_and]

private theorem effects (view : ViewAt r k t) (src : Linked r k n t cfg z s)
    (dest : Boundary r j u)
    (effect : mbedFootprint f entry (slotCpu r (k+n)) (slotCpu r j)) :
    SameTransport s u ∧ LibraryChanges f s u (stackPtr entry).toNat := by
  have delta := LibraryChanges.ofFootprint effect (src.lifted.backed view)
  exact Segment.transfer src.toBoundary dest (Segment.same effect) delta

private theorem stillPending (live : InLibrary r k i (k+n) f)
    (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1)))) (le : n ≤ m)
    (quiet : NoSend r (k+n) (k+m)) (here : mbedCode (slotCpu r (k+m)).RIP) :
    InLibrary r k i (k+m) f := by
  rcases Nat.eq_or_lt_of_le le with rfl | later
  · exact live
  have path : NoSend r (k+n+1) (k+m) :=
    ⟨fun j lo hi => quiet.quiet j (by omega) hi,
      fun j lo hi => quiet.region j (by omega) hi⟩
  exact live.throughCallback rfl (by omega) path outer here

end SegmentWire

theorem LibraryChanges.serviceImage {top : Nat} (changes : LibraryChanges f s u top)
    (image : Mapped ServiceElf.image s) : Mapped ServiceElf.image u :=
  changes.read.change.mapped image (by rw [ServiceElf.address,ServiceElf.width]; decide) (by decide)

theorem segmentLibraryAdvance (seen : Observed) : LibraryAdvance := by
  intro r ed k i n t cfg z s f pin cut view lib _ link live outer image
  have kt : k ≤ t := by have := link.bound; omega
  have window := seen.window cut.kernel r ed pin k t live.first kt cut.cov lib view
  obtain ⟨stop,_,_,ticks,exit⟩ := live.segment lib link.bound outer
    (serviceUser_iff.mpr link.user)
  rcases exit with ⟨eq,_⟩ | ⟨d,eq,lo,lt,capable,pre,here,post,ip,_,clear,ready,effect,edge⟩ |
      ⟨d,eq,lo,lt,_,post,back,result,clear,effect⟩
  · subst stop
    exact .inl (link.toAtCut.finish cut.kernel cut.cov cut.first link.bound
      (SegmentWire.noBell cut link.user (Nat.le_refl _) ticks))
  · subst stop
    obtain ⟨m,rfl⟩ : ∃ m, d = k+m := ⟨d-k,by omega⟩
    have le : n ≤ m := by omega
    obtain ⟨v,before,_,_⟩ := Segment.guest view (Nat.le_add_right k m) (Nat.le_of_lt lt) pre clear
      (window _ (by omega) (Nat.le_of_lt lt) (serviceUser_iff.mp pre))
    obtain ⟨w,after,step,_⟩ := Segment.guest view (by omega : k ≤ k+m+1) lt post ready
      (window _ (by omega) lt (serviceUser_iff.mp post))
    have path : ∀ j, k+n ≤ j → j < k+m → mbedTick r i j :=
      fun j jl jh => ticks j jl (by omega)
    obtain ⟨next,quiet⟩ := SegmentWire.linkTo cut link le (Nat.le_of_lt lt) before
      path (.inl (.inr (.inr (.inr here))))
    obtain ⟨same,changes⟩ := SegmentWire.effects view link before effect
    have atCall := SegmentWire.stillPending live outer le quiet here
    have jumped := (SegmentWire.effects view next after edge).2
    have mapped := (changes.join jumped).serviceImage (image capable)
    refine .inr ⟨m,v,next,same,quiet,changes,.inr (.inr ⟨le,lt,atCall,w,after,?_⟩)⟩
    rcases ip with send | receive
    · exact .inl ⟨mapped,step,by decide,after.rip.symm.trans send⟩
    · exact .inr ⟨mapped,step,by decide,after.rip.symm.trans receive⟩
  · subst stop
    obtain ⟨m,rfl⟩ : ∃ m, d = k+m := ⟨d-k,by omega⟩
    obtain ⟨v,dest,ready,_⟩ := Segment.guest view (by omega : k ≤ k+m+1) lt post clear
      (window _ (by omega) lt (serviceUser_iff.mp post))
    have outside : ¬ CallbackSite (slotCpu r (k+m+1)).RIP := fun h => outer (back.1 ▸ h)
    obtain ⟨next,quiet⟩ := SegmentWire.linkTo (m := m+1) cut link (by omega) lt dest
      ticks (.inr outside)
    obtain ⟨same,changes⟩ := SegmentWire.effects view link dest effect
    exact .inr ⟨m+1,v,next,same,quiet,changes,.inr (.inl ⟨by omega,ready,back,result⟩)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
