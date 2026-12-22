import Harness.Proofs.Guarantees.SegmentBoundary
import Harness.Proofs.ProcessScrubWindow
import Harness.Proofs.ProcessTransportBioGuest
import Harness.Proofs.ProcessTransportCursorJournalWalk
import Harness.Proofs.ProcessTransportCursorSample
import Harness.Proofs.ProcessTransportReadDeltaJournalAdvance

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Machine (stackTop gpr)
open Kernel.Spec.PacketFilter (FilterConfig)
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSlot (SecureForeign pcAt)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.Headline.Transport (Socket)
open _root_.Harness.Proofs.ProcessScrub (Observed)
open _root_.Harness.Proofs.ServiceObservable
  (TlsPending TlsResumed arrival_iff serviceUser_iff)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

namespace SegmentJournal

variable {r : KernelRun} {k i n j t b : Nat} {f : SecureForeign}
    {cfg : FilterConfig} {z : Socket} {s : Slot.CPU}

private theorem postCalls (walk : ∀ a, j ≤ a → a < b → mbedTick r i a) :
    PostCalls r j b := by
  intro a lo hi call
  have user : serviceUser r a = true := serviceUser_iff.mpr ⟨call.1,call.2.1⟩
  have allowed := (((walk a lo hi).2 user).2.2.1 call).2
  change (gpr (slotCpu r a) 0).toNat ∈ [32,33,34,35]
  rcases allowed with ⟨_,rax,_⟩ | ⟨_,rax,_⟩ <;> rw [rax] <;> decide

private theorem prefixOfSegment (link : JournalLinked (i+1) r k n t cfg z s)
    (pending : InLibrary r k i (k+n) f)
    (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1))))
    (walk : ∀ a, k+n ≤ a → a < b → mbedTick r i a)
    (last : serviceUser r b = true → mbedInsideRegion (slotCpu r b).RIP) :
    JournalCut r (i+1) b ∧ TlsPending r i b := by
  have region (a : Nat) (lo : k+n ≤ a) (hi : a ≤ b) (user : serviceUser r a = true) :
      mbedInsideRegion (slotCpu r a).RIP := by
    rcases Nat.lt_or_eq_of_le hi with lt | rfl
    · exact ((walk a lo lt).2 user).1
    · exact last user
  refine ⟨⟨?_,link.calls.append (postCalls walk)⟩,?_⟩
  · intro a ia ab
    rcases Nat.lt_or_ge a (k+n) with before | lo
    · exact link.quiet a ia before
    have miss {off : Nat} (outside : ¬ mbedInsideRegion (pcAt off)) :
        serviceArrival r a off = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨_,user,ip⟩ := arrival_iff.mp hit
      have here : mbedInsideRegion (r.state (a+1)).cpu.RIP := region (a+1) (by omega) ab user
      exact outside (ip ▸ here)
    refine ⟨miss ?_,(walk a lo ab).1,miss ?_,miss ?_⟩ <;>
      unfold mbedInsideRegion mbedCode mbedPc <;> decide
  · intro a ia ab user back
    rcases Nat.lt_or_ge a (k+n) with before | lo
    · exact pending.pending a ia (Nat.le_of_lt before) user back
    have site : CallbackSite (slotCpu r a).RIP := Segment.site (region a lo ab user)
    exact outer (back.1 ▸ site)

theorem advance (seen : Observed) : JournalAdvance := by
  intro r ed k i n t cfg z s f pin cut view lib _ link pending outer text
  have kt : k ≤ t := Nat.le_trans (Nat.le_add_right k n) link.bound
  have window := seen.window cut.kernel r ed pin k t pending.first kt cut.cov lib view
  have backed := sampleBacked view (Nat.le_add_right k n) link.bound link.user
  obtain ⟨stop,_,_,walk,outcome⟩ := pending.segment lib link.bound outer
    (serviceUser_iff.mpr link.user)
  rcases outcome with ⟨eq,atCut⟩ |
      ⟨d,eq,lo,dt,capable,user,code,after,ip,args,_,clear,first,second⟩ |
      ⟨d,eq,lo,dt,user,after,back,result,clear,effect⟩
  · subst stop
    have journal := (prefixOfSegment link pending outer walk (fun h => (atCut h).1)).1
    exact .cut journal.1 journal.2
  · subst stop
    obtain ⟨m,rfl⟩ : ∃ m, d = k+m := ⟨d-k,by omega⟩
    obtain ⟨prior,waiting⟩ := prefixOfSegment (b := k+m) link pending outer
      (fun a ka ad => walk a ka (Nat.lt_succ_of_lt ad)) (fun _ => .inr (.inr (.inr code)))
    have live : InLibrary r k i (k+m) f :=
      ⟨pending.first,pending.key,pending.lo,Nat.lt_of_lt_of_le pending.before lo,
        pending.entry,pending.caller,pending.args,waiting,code,pending.returnSite⟩
    have win := window (k+m+1) (by omega) dt (serviceUser_iff.mp after)
    obtain ⟨w,dest,ready,_⟩ := Segment.guest view (by omega : k ≤ k+m+1) dt after clear win
    have atCall := sampleBacked view (Nat.le_add_right k m) (Nat.le_of_lt dt)
      (serviceUser_iff.mp user)
    obtain ⟨same,changes⟩ := Segment.transfer link.toBoundary dest
      ((Segment.same first).trans (Segment.same second))
      ((LibraryChanges.ofFootprint first backed).join (LibraryChanges.ofFootprint second atCall))
    have mapped := changes.read.change.mapped (text capable)
      (by rw [ServiceElf.address,ServiceElf.width]; decide) (by decide)
    have site : Http.Cpu.At w 0x1630 ∨ Http.Cpu.At w 0x1685 := by
      rcases ip with send | recv
      · exact .inl ⟨mapped,ready,by decide,dest.rip.symm.trans send⟩
      · exact .inr ⟨mapped,ready,by decide,dest.rip.symm.trans recv⟩
    have safe : JournalTarget w.RIP := by
      rcases site with send | recv
      · rw [send.ip]; decide
      · rw [recv.ip]; decide
    have next := prior.advance dest safe
    exact .bio (m := m) (by omega) live capable ⟨dest,link.reach,dt,next.1,next.2⟩
      same changes (dest.arguments args) site
  · subst stop
    obtain ⟨m,rfl⟩ : ∃ m, d = k+m := ⟨d-k,by omega⟩
    obtain ⟨prior,waiting⟩ := prefixOfSegment (b := k+m) link pending outer
      (fun a ka ad => walk a ka (Nat.lt_succ_of_lt ad))
      (fun h => ((walk (k+m) lo (Nat.lt_succ_self _)).2 h).1)
    have win := window (k+m+1) (by omega) dt (serviceUser_iff.mp after)
    obtain ⟨w,dest,ready,_⟩ := Segment.guest view (by omega : k ≤ k+m+1) dt after clear win
    obtain ⟨same,changes⟩ := Segment.transfer link.toBoundary dest (Segment.same effect)
      (LibraryChanges.ofFootprint effect backed)
    have resume : TlsResumed r i (k+m) :=
      ⟨Nat.lt_of_lt_of_le pending.before lo,waiting,prior.1,user,after,back,
        fun _ eq => arrival_iff.mpr ⟨user,after,back.1.trans eq⟩⟩
    refine .returned (m := m+1) (by omega)
      ⟨dest,link.reach,dt,fun _ lo hi => by omega,.empty⟩
      same changes ready back result ?_ (prior.2.ordinary dest.user)
    rw [show k+(m+1)-1 = k+m by omega]
    exact resume

end SegmentJournal
end JobChannel.HTTPS.Agent.ServiceElf.Transport
