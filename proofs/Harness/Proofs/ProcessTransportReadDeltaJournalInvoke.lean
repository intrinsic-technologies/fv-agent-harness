import Harness.Proofs.ProcessTransportReadDeltaJournalBio
import Harness.Proofs.ProcessTransportReadDeltaFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Machine (stackPtr)
open JobChannel.Controller (Edition)
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Proofs.ServiceObservable (TlsResumed)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

theorem journalOnlineCalls (advance : JournalAdvance)
    (send : JournalSendBlock) (recv : RecvBlock.Journal) : JournalOnlineCalls := by
  intro r ed k n t cfg z p s f pin cut view lib forms initial image pending outer
  suffices go : ∀ fuel a, ∀ (b : Slot.CPU) (y : Socket) (q : Peer),
      n+1 ≤ a → t ≤ k+a+fuel → JournalSession (k+n+1) r k a t cfg y q b →
      InLibrary r k (k+n) (k+a) f → y.prior = z.prior →
      LibraryChanges f s b (stackPtr (slotCpu r (k+n+1))).toNat →
      JournalCut r (k+n+1) t ∨
        ∃ m x o v, n+1 < m ∧ JournalSession (k+m) r k m t cfg x o v ∧
          x.prior = z.prior ∧ LibraryReturn f s v ∧
          TlsResumed r (k+n) (k+m-1) ∧ PostCalls r (k+n+1) (k+m) from
    go t (n+1) s z p (Nat.le_refl _) (by omega) initial pending rfl (.refl _ _ _)
  intro fuel
  induction fuel with
  | zero =>
    intro a b y q _ hi current _ _ _
    exact .inl (current.link.finishCut (by have := current.link.bound; omega))
  | succ fuel ih =>
    intro a b y q lo hi current live prior acc
    have mapped := acc.read.change.mapped image
      (by rw [ServiceElf.address,ServiceElf.width]; decide) (by decide)
    cases advance pin cut view lib forms current.link live outer (fun _ => mapped) with
    | cut quiet calls => exact .inl ⟨quiet,calls⟩
    | @returned j u later link same changes ready back result resume calls =>
      have frame := InvocationFrame.ofChanges (i := k+n) initial.link.toBoundary link.toBoundary
        (acc.join changes) ready back result
      exact .inr ⟨j,y,q,u,by omega,current.keepNetwork view link same,prior,
        frame.returned initial.link.toBoundary link.toBoundary,resume,calls⟩
    | @bio j w later beforeCall _ link same changes args site =>
      have entry := current.keepNetwork view link same
      rcases entry.bioFramed args send recv cut view forms beforeCall outer site with
          done | ⟨m,x,o,u,lt,last,next,index,callback⟩
      · exact .inl done
      · exact ih m u x o (by omega) (by omega) last next (index.trans prior)
          ((acc.join changes).join callback)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
