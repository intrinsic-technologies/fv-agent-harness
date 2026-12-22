import Harness.Proofs.ProcessTransportCursorLift
import Harness.Proofs.ProcessTransportCursorPrefix

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.PacketFilter Kernel.Spec.Guarantees
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign pcAt)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ServiceObservable (arrival_iff serviceUser_iff)
open Kernel.Spec.Machine (stackTop)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {i j k n t : Nat} {f : SecureForeign} {s u : Slot.CPU}
    {cfg : FilterConfig} {z : Socket}

structure InLibrary (r : KernelRun) (k i j : Nat) (f : SecureForeign) : Prop where
  first : FirstUser r.state k
  key : Main.bootKey r k ≠ none
  lo : k ≤ i
  before : i < j
  entry : serviceArrival r i f.pc = true
  caller : ¬ mbedCode (r.state i).cpu.RIP
  args : mbedArguments f (slotCpu r (i+1))
  pending : ∀ a, i < a → a ≤ j → serviceUser r a = true →
    ¬ mbedReturn (slotCpu r (i+1)) (slotCpu r a)
  here : mbedCode (r.state j).cpu.RIP
  returnSite : stackTop (slotCpu r (i+1)) ≠ pcAt ServiceSite.connect

theorem Segment.site {pc : BitVec 64} (inside : mbedInsideRegion pc) : CallbackSite pc := by
  rcases inside with h | h | h | h
  · have hi := h.2
    change pc.toNat < 0x100000164 at hi
    exact .inl (by omega)
  · have hi := h.2
    change pc.toNat < 0x1000012aa at hi
    exact .inl (by omega)
  · change 0x100001615 ≤ pc.toNat ∧ pc.toNat < 0x100001630 at h
    exact .inr (.inl (by omega))
  · exact librarySite h

theorem InLibrary.segment (pending : InLibrary r k i j f) (lib : TlsLibraryContractAt r t)
    (le : j ≤ t)
    (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1)))) (pre : serviceUser r j = true) :
    mbedSegment r t i j f := by
  have kt := Nat.le_trans pending.lo (Nat.le_trans (Nat.le_of_lt pending.before) le)
  exact (lib k pending.first kt pending.key).1 i j pending.lo pending.before le f
    pending.entry pending.caller pending.args (fun inside => outer (Segment.site inside))
    pending.pending pre pending.here

theorem InLibrary.bio (pending : InLibrary r k i j f) (lib : TlsLibraryContractAt r t)
    (le : j < t) (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1))))
    (pre : serviceUser r j = true) (post : serviceUser r (j+1) = true)
    (dst : (slotCpu r (j+1)).RIP = pcAt ServiceSite.sendBlock ∨
      (slotCpu r (j+1)).RIP = pcAt ServiceSite.receiveBlock) :
    mbedBioCapable f ∧ bioArguments (slotCpu r (i+1)) (slotCpu r (j+1)) ∧
    mbedFootprint f (slotCpu r (i+1)) (slotCpu r j) (slotCpu r (j+1)) := by
  obtain ⟨_,_,_,_,stop⟩ := pending.segment (lib.mono (show j+1 ≤ t from le))
    (Nat.le_succ _) outer pre
  rcases stop with ⟨_,cut⟩ | ⟨d,_,lo,hi,cap,_,_,_,_,args,_,_,_,foot⟩ |
      ⟨d,_,lo,hi,_,_,back,_⟩
  · have inside := (cut post).1
    rcases dst with h | h <;> rw [h] at inside
    · exact False.elim <| (by unfold mbedInsideRegion mbedCode; decide : ¬ mbedInsideRegion (pcAt ServiceSite.sendBlock)) inside
    · exact False.elim <| (by unfold mbedInsideRegion mbedCode; decide : ¬ mbedInsideRegion (pcAt ServiceSite.receiveBlock)) inside
  · obtain rfl : d = j := by omega
    exact ⟨cap,args,foot⟩
  · obtain rfl : d = j := by omega
    exfalso
    apply outer
    rw [← back.1]
    rcases dst with h | h <;> rw [h] <;> decide

theorem Linked.library (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (lib : TlsLibraryContractAt r t) (pending : InLibrary r k i (k+n) f)
    (online : z.phase = .online) (lt : k+n < t) (dest : Boundary r (k+n+1) u)
    (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1))))
    (dst : u.RIP = pcAt ServiceSite.sendBlock ∨ u.RIP = pcAt ServiceSite.receiveBlock) :
    SameTransport s (Slot.cpu r (k+n+1)) ∧
    bioArguments (slotCpu r (i+1)) (Slot.cpu r (k+n+1)) ∧
    ((NoSend r (k+n) (k+n+1) ∧ Linked r k (n+1) t cfg z (Slot.cpu r (k+n+1))) ∨
      (callbackEntry r (k+n) = true ∧
        Linked r k (n+1) t cfg (offer z (callbackData r (k+n))) (Slot.cpu r (k+n+1)))) := by
  have pre : serviceUser r (k+n) = true := serviceUser_iff.mpr h.user
  have post : serviceUser r (k+n+1) = true := serviceUser_iff.mpr dest.user
  have atBio := dst.imp (dest.rip.trans ·) (dest.rip.trans ·)
  obtain ⟨_,args,_,_,mem⟩ := pending.bio lib lt outer pre post atBio
  refine ⟨h.toBoundary.liftSame.trans mem,args,?_⟩
  cases send : serviceArrival r (k+n) ServiceSite.sendBlock with
  | false =>
    have quiet : Quiet r (k+n) := by
      refine ⟨?_,by rw [callbackEntry,send,Bool.false_and]⟩
      apply Bool.eq_false_iff.mpr
      intro hit
      have addr : (Slot.cpu r (k+n+1)).RIP = pcAt ServiceSite.connect := (arrival_iff.mp hit).2.2
      rcases atBio with eq | eq <;> rw [eq] at addr <;> revert addr <;> decide
    have no := NoSend.one (librarySite pending.here) send
    exact .inl ⟨no,⟨dest.lifted,⟨h.toRecorded.quiet quiet,
      (sameAtUser p.frames lt h.user.1).trans h.frames⟩,lt⟩⟩
  | true =>
    have hit : callbackEntry r (k+n) = true := by
      rw [callbackEntry,send,Bool.true_and]
      exact pending.here
    exact .inr ⟨hit,⟨dest.lifted,h.toAtCut.callback p.frames lt online hit,lt⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
