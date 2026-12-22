import Harness.Proofs.ProcessTransportCursorBell
import Harness.Proofs.ProcessTransportCursorOffers
import Harness.Proofs.Headline.TransportPrefix
import Harness.Proofs.Headline.TransportTracked
import Harness.Proofs.SpecSupport.Platform.Charged

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open Kernel.Spec.PacketFilter Kernel.Spec.Guarantees
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessWire (NoBell submissions bellStep)
open JobChannel.Network.Fixture (Seed)

variable {r : KernelRun} {k n m t : Nat} {cfg : FilterConfig} {z : Socket}

structure AtCut (r : KernelRun) (k n : Nat) (cfg : FilterConfig) (z : Socket)
    : Prop extends Recorded r k n cfg z where
  frames : submissions r (k+n) = z.frames

theorem AtCut.initial (ok : FramesFromService r t) (le : k ≤ t)
    (boot : ∀ j < k, (r.state j).cpu.CPL ≠ 3) (cfg : FilterConfig) :
    AtCut r k 0 cfg {} := by
  have no : NoBell r 0 k := by
    intro d _ lt
    apply Classical.byContradiction
    intro b
    obtain ⟨a,p,eq,_⟩ := bellStep ok (Nat.lt_of_lt_of_le lt le) b
    have earlier := p.request.1
    exact boot a.issue (by omega) p.request.2.1.1
  exact ⟨.initial r k cfg,no.same (Nat.zero_le _)⟩

theorem sameAtUser (ok : FramesFromService r t) (lt : n < t)
    (user : (r.state n).cpu.CPL = 3) : submissions r (n+1) = submissions r n := by
  have no : NoBell r n (n+1) := by
    intro d lo hi
    have eq : d = n := by omega
    subst d
    apply Classical.byContradiction
    intro b
    obtain ⟨a,p,eq,_⟩ := bellStep ok lt b
    have earlier := p.request.1
    have clash := (p.request.2.2.2.2 n (by omega) (by omega)).1
    exact (by decide : (3 : Int) ≠ 0) (user.symm.trans clash)
  exact no.same (Nat.le_succ _)

theorem AtCut.connect (h : AtCut r k n cfg z) (ok : FramesFromService r t) (lt : k+n < t)
    (idle : z.phase = .idle) (arrive : serviceArrival r (k+n) ServiceSite.connect = true)
    (seed : Seed) : AtCut r k (n+1) cfg (netConnect z seed) := by
  have user := (_root_.Harness.Proofs.ServiceObservable.serviceUser_iff.mp
    (_root_.Harness.Proofs.ServiceObservable.arrival_iff.mp arrive).1).1
  exact ⟨h.toRecorded.connect idle arrive seed,(sameAtUser ok lt user).trans h.frames⟩

theorem AtCut.callback (h : AtCut r k n cfg z) (ok : FramesFromService r t) (lt : k+n < t)
    (online : z.phase = .online) (arrive : callbackEntry r (k+n) = true) :
    AtCut r k (n+1) cfg (offer z (callbackData r (k+n))) := by
  have recd := h.toRecorded.callback online arrive
  simp only [callbackEntry,Bool.and_eq_true] at arrive
  have user := (_root_.Harness.Proofs.ServiceObservable.serviceUser_iff.mp
    (_root_.Harness.Proofs.ServiceObservable.arrival_iff.mp arrive.1).1).1
  exact ⟨recd,(sameAtUser ok lt user).trans h.frames⟩

theorem AtCut.interval (h : AtCut r k n cfg z) (le : n ≤ m)
    (quiet : ∀ i, n ≤ i → i < m → Quiet r (k+i)) (none : NoBell r (k+n) (k+m)) :
    AtCut r k m cfg z :=
  ⟨h.toRecorded.interval le quiet,(none.same (by omega)).trans h.frames⟩

theorem AtCut.localStep (h : AtCut r k n cfg z)
    (a : _root_.Harness.Proofs.Headline.Transport.Action) (ok : Enabled z a)
    (internal : Internal a)
    (noFrame : (_root_.Harness.Proofs.Headline.Transport.step cfg z a).frames = z.frames) :
    AtCut r k n cfg (_root_.Harness.Proofs.Headline.Transport.step cfg z a) :=
  ⟨h.toRecorded.internal a ok internal,h.frames.trans noFrame.symm⟩

theorem AtCut.copy (h : AtCut r k n cfg z) (online : z.phase = .online) (count : Nat) :
    AtCut r k n cfg (xportSend z count) :=
  h.localStep (.copy count) online trivial rfl

theorem AtCut.ack (h : AtCut r k n cfg z) (online : z.phase = .online) (ack : UInt32) :
    AtCut r k n cfg (onAck z ack) :=
  h.localStep (.poll (.accepted ack)) online trivial rfl

theorem AtCut.rewind (h : AtCut r k n cfg z) (online : z.phase = .online) :
    AtCut r k n cfg {z with q := z.q.rewind} :=
  h.localStep (.poll .timeout) online trivial rfl

theorem AtCut.close (h : AtCut r k n cfg z) (online : z.phase = .online) :
    AtCut r k n cfg (netClose z) :=
  h.localStep .close online trivial rfl

theorem AtCut.finish (h : AtCut r k n cfg z) (kernel : JobChannel.HTTPS.Agent.Kernel)
    (cov : r.Covered t) (first : k = userStart r t) (bound : k+n ≤ t)
    (stopped : NoBell r (k+n) t) : WireFromTls r t := by
  have pre : wire r t <+: submissions r t :=
    (_root_.Harness.Proofs.ProcessKernel.frames kernel cov).1
  rw [stopped.same bound,h.frames] at pre
  apply h.reach.wireFromTls pre (kernel.accounted r t cov).budget.1
  unfold transportAt
  rw [← first]
  exact h.toRecorded.extendsAt (by omega)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
