import Harness.Proofs.Guarantees.ScheduledCoreProof
import Harness.Proofs.Headline.ProcessWireJoinSpec
import Harness.Proofs.Headline.ProcessWireJoinSteps
import Harness.Proofs.Guarantees.KernelClauses
import Harness.Proofs.Guarantees.ScheduledCore
import Kernel.Proofs.ClockCall.Physical
import Kernel.Proofs.ProcessBoundary
import Harness.Proofs.ProcessPinned
import Kernel.Proofs.ProcessSwitchScalar
import Kernel.Proofs.ProcessSwitchServiceResume
import Harness.Proofs.ProcessSlotServiceLaunch
import Harness.Proofs.ProcessSlotServiceCursor
import Harness.Proofs.Headline.Wire
import Harness.Proofs.Headline.ProcessWireJoinForms
import Harness.Proofs.Headline.ProcessWireJoinRoute
import Kernel.Proofs.ProcessSwitchReady

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace Harness.Proofs.Headline
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open Harness.Spec.Headline JobChannel.HTTPS.Agent
open JobChannel.Controller (Edition)

def WirePrivacyAtCuts : Prop :=
  ∀ {ρ : Type} (coins : List ρ) (left right : ρ → KernelRun) (ed ed' : Edition) (t : Nat),
    (∀ z ∈ coins,
      PinnedRun (left z) ed ∧ PinnedRun (right z) ed' ∧
      (left z).Covered t ∧ (right z).Covered t ∧
      TlsLibraryContractAt (left z) t ∧ TlsLibraryContractAt (right z) t) →
    WirePrivacy coins left right t

theorem closeWirePrivacy (wireAt : WireAtCuts) : WirePrivacyAtCuts := by
  intro ρ coins left right ed ed' t valid
  apply wirePrivacy
  intro z member
  obtain ⟨l,r,cl,cr,tl,tr⟩ := valid z member
  exact ⟨wireAt _ ed l t cl tl,wireAt _ ed' r t cr tr⟩

end Harness.Proofs.Headline
