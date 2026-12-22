import Harness.Proofs.DeploymentCheck
import Harness.Proofs.Guarantees
import Harness.Proofs.Guarantees.SegmentConfinement
import Harness.Proofs.Guarantees.SegmentEgress
import Harness.Proofs.Guarantees.SegmentIngress

namespace Harness.Proofs
open Harness.Spec Harness.Spec.Headline

theorem everyDeployment : ∀ d : Deployment, d.Permitted → @Guarantees d :=
  all_of_selected ⟨Selected.pinnedEgressGuarantee, Selected.pinnedConfinementGuarantee,
    Selected.pinnedIngressGuarantee, Selected.pinnedBootWitness⟩

theorem acceptedImages {b : DeploymentCheck.Images} (ok : DeploymentCheck.accepts b = true) :
    ∃ (d : Deployment) (ed : JobChannel.Controller.Edition),
      d.Permitted ∧ DeploymentCheck.Matches b d ed ∧
      Kernel.Spec.Guarantees.ConfiguredGuarantees d.destination ∧
      @Guarantees d := by
  obtain ⟨d, ed, permitted, files⟩ := DeploymentCheck.accepted b ok
  exact ⟨d, ed, permitted, files, Kernel.Proofs.Guarantees.everyDestination d.destination,
    everyDeployment d permitted⟩

end Harness.Proofs

namespace Harness.Statements
open Kernel.Spec.Execution
open JobChannel.Controller (Edition)
open JobChannel.HTTPS (ProviderLog)
open JobChannel.HTTPS.Agent
open Harness.Spec.Headline

theorem pinnedEgressGuarantee :
  ∀ (deployment : Harness.Spec.Deployment), deployment.Permitted →
    letI := deployment
    (∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ t, r.Covered t →
      let k := userStart r t
      let n := t - k
      FramesFromService r t ∧
      (TlsLibraryContractAt r t → AuthorizedWrites r k n) ∧
      (ServiceElf.Main.bootKey r k = none → tlsOut r k n = [] ∧ wire r t = []) ∧
      CoreRequests r k n ed ∧
      (TlsLibraryContractAt r t → WireFromTls r t)) ∧
    (∀ {ρ : Type} (coins : List ρ) (left right : ρ → KernelRun) (ed ed' : Edition) (t : Nat),
      (∀ z ∈ coins,
        PinnedRun (left z) ed ∧ PinnedRun (right z) ed' ∧
        (left z).Covered t ∧ (right z).Covered t ∧
        TlsLibraryContractAt (left z) t ∧ TlsLibraryContractAt (right z) t) →
      WirePrivacy coins left right t) :=
  fun d permitted => (Harness.Proofs.everyDeployment d permitted).1

theorem pinnedConfinementGuarantee :
  ∀ (deployment : Harness.Spec.Deployment), deployment.Permitted →
    letI := deployment
    (∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ t, r.Covered t →
      let k := userStart r t
      let n := t - k
      RoleRights r t ∧ HiddenReadsConfined r t ∧ HostSecretIsolated r k n ∧
      ApiTokenAccess r k t ∧
      Kernel.Spec.CoveredRun.TokenFileIsolated r.toKernelRun t ∧
      WritesConfined r t ∧
      KernelSafeAt r t ∧
      (TlsLibraryContractAt r t → KeyScrubbed r k n)) ∧
    (∀ (r s : KernelRun) (ed : Edition), PinnedRun r ed → PinnedRun s ed →
      SameExceptLoginKey r s →
      ∀ t u, r.Covered t → s.Covered u →
        TlsLibraryContractAt r t → TlsLibraryContractAt s u →
        let k := userStart r t
        let j := userStart s u
        (ServiceElf.Main.bootKey r k).map List.length =
          (ServiceElf.Main.bootKey s j).map List.length →
        SameProviderReplies r k (t - k) s j (u - j) →
        RepliesAgree r k (t - k) s j (u - j)) :=
  fun d permitted => (Harness.Proofs.everyDeployment d permitted).2.1

theorem pinnedIngressGuarantee :
  ∀ (deployment : Harness.Spec.Deployment), deployment.Permitted →
    letI := deployment
    ∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ t, r.Covered t →
      let k := userStart r t
      let n := t - k
      RejectedFramesIsolated r t ∧
      (∀ server : ProviderLog, TlsLibraryContractAt r t → ProviderAuthentic r server →
        OrderedCommands r k n ed server (tlsExchanges r k n) ∧
        NoUnansweredCommands r k n server) ∧
      CommandsAccepted r k n ∧
      WorkspaceCalls r k n ∧
      ChildConfinement r k n ∧
      FilesOutsideWorkUnchanged r k n :=
  fun d permitted => (Harness.Proofs.everyDeployment d permitted).2.2.1

theorem pinnedBootWitness :
  ∀ (deployment : Harness.Spec.Deployment), deployment.Permitted →
    letI := deployment
    ∀ ed : Edition, ∃ quietRun interruptedRun : KernelRun,
      interruptedRun = { quietRun with signals := Harness.Spec.BootWitness.witnessSignals } ∧
      PinnedRun quietRun ed ∧ PinnedRun interruptedRun ed ∧
      (∃ k > 0, quietRun.Covered k ∧ Harness.Spec.BootWitness.BootOutcome ed quietRun noSignals k) ∧
      Harness.Spec.BootWitness.Interrupted interruptedRun ∧
      ∃ j > 2, interruptedRun.Covered j ∧
        Harness.Spec.BootWitness.BootOutcome ed interruptedRun Harness.Spec.BootWitness.witnessSignals j ∧
        (interruptedRun.state j).cpu.Current_Event = .Interrupt_Event :=
  fun d permitted => (Harness.Proofs.everyDeployment d permitted).2.2.2

end Harness.Statements
