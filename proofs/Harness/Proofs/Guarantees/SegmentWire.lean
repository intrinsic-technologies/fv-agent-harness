import Harness.Proofs.Guarantees.WirePage

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Machine (stackPtr)
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSlot (SecureForeign pcAt)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ProcessScrub (Observed)
open _root_.Harness.Proofs.ServiceObservable (serviceUser_iff)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

private theorem noBio {f : SecureForeign} (without : WithoutBio f) : ¬ mbedBioCapable f := by
  rintro (hs | wr | rd | close)
  · exact without.2.2.1 hs
  · exact without.2.1 wr
  · exact without.1 rd
  · exact without.2.2.2 close

theorem segmentOfflineCalls (seen : Observed) : OfflineCalls := by
  intro r ed k n t cfg z s f pin cut view lib forms initial pending outer without
  have advance : LibraryAdvance := segmentLibraryAdvance seen
  have excluded := noBio without
  suffices go : ∀ fuel a, ∀ u : Slot.CPU,
      n+1 ≤ a → t ≤ k+a+fuel → Linked r k a t cfg z u →
      InLibrary r k (k+n) (k+a) f → SameTransport s u → NoSend r (k+n+1) (k+a) →
      LibraryChanges f s u (stackPtr (slotCpu r (k+n+1))).toNat →
      WireFromTls r t ∨ ∃ m v, n+1 < m ∧ Linked r k m t cfg z v ∧ SameTransport s v ∧
        NoSend r (k+n+1) (k+m) ∧ LibraryReturn f s v from
    go t (n+1) s (Nat.le_refl _) (by omega) initial pending (fun _ _ => rfl) .empty (.refl _ _ _)
  intro fuel
  induction fuel with
  | zero =>
    intro a u _ hi current _ _ _ _
    exact .inl (current.finish cut.kernel cut.cov cut.first (by have := current.bound; omega))
  | succ fuel ih =>
    intro a u lo hi current live kept prior acc
    rcases advance pin cut view lib forms current live outer (fun cap => (excluded cap).elim) with
      done | ⟨m,v,link,same,quiet,step,progress⟩
    · exact .inl done
    have full := acc.join step
    rcases progress with ⟨later,next⟩ | ⟨later,ready,back,result⟩ |
        ⟨_,lt,next,w,dest,site⟩
    · exact ih m v (by omega) (by omega) link next (kept.trans same) (prior.join quiet) full
    · have frame := InvocationFrame.ofChanges (i := k+n) initial.toBoundary link.toBoundary
        full ready back result
      exact .inr ⟨m,v,by omega,link,kept.trans same,prior.join quiet,
        frame.returned initial.toBoundary link.toBoundary⟩
    · have dst : (slotCpu r (k+m+1)).RIP = pcAt ServiceSite.sendBlock ∨
          (slotCpu r (k+m+1)).RIP = pcAt ServiceSite.receiveBlock :=
        site.imp (fun out => dest.rip.trans out.ip) (fun recv => dest.rip.trans recv.ip)
      exact (excluded (next.bio lib lt outer (serviceUser_iff.mpr link.user)
        (serviceUser_iff.mpr dest.user) dst).1).elim

theorem segmentOnlineCalls (seen : Observed) : OnlineCalls :=
  framedInvocationsFromSegment (segmentLibraryAdvance seen)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
