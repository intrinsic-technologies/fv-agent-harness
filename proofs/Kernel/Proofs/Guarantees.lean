import Kernel.Proofs.ConfiguredCheck
import Kernel.Proofs.PremiseCheck
import Kernel.Proofs.ConsoleReadyExport

namespace Kernel.Proofs.Configured
open Kernel.Spec Kernel.Spec.PinnedKernel
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

theorem testDestination_iff_pinned : ConfiguredGuarantees testDestination ↔
    EgressGuarantee pinnedKernel testDestination KernelLinkMap.pinned.adoptedMacAddr ∧
    ConfinementGuarantee pinnedKernel testDestination ∧ IngressGuarantee pinnedKernel := by
  unfold ConfiguredGuarantees
  rw [pinned]

theorem accepted {b : ByteArray} (ok : acceptsImage b = true) :
    ∃ d, Permitted d ∧ b = (configured d).kernelBytes ∧
      KernelImage (configured d) d ∧ PremisesInhabited (configured d) := by
  obtain ⟨d, hd, eq⟩ := (accepts_iff b).mp ok
  exact ⟨d, hd, eq, kernelImage d, PremiseCheck.configuredPremises d⟩

end Kernel.Proofs.Configured

namespace Kernel.Proofs.Guarantees
open Kernel.Spec.Guarantees
set_option autoImplicit false

theorem everyDestination : ∀ d, ConfiguredGuarantees d :=
  fun d => (everyDestinationAll d).1

theorem acceptedImage {b : ByteArray} (ok : acceptsImage b = true) :
    ∃ d, Permitted d ∧ b = (configured d).kernelBytes ∧
      ConfiguredGuarantees d ∧ Definitions.PremisesInhabited (configured d) := by
  obtain ⟨d, hd, hb, _, init⟩ := Configured.accepted ok
  exact ⟨d, hd, hb, everyDestination d, init⟩

end Kernel.Proofs.Guarantees

namespace Kernel.Statements
open Kernel.Spec.Guarantees

theorem fullGuarantees :
    ∀ d, Permitted d → ConfiguredGuarantees d :=
  fun d _ => Kernel.Proofs.Guarantees.everyDestination d

end Kernel.Statements

namespace Kernel.Proofs.Internal
open Kernel.Spec Kernel.Spec.PinnedKernel
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

theorem pinnedExecution :
    EgressGuarantee pinnedKernel testDestination KernelLinkMap.pinned.adoptedMacAddr ∧
    ConfinementGuarantee pinnedKernel testDestination ∧ IngressGuarantee pinnedKernel :=
  Configured.testDestination_iff_pinned.mp
    (Kernel.Statements.fullGuarantees testDestination Configured.testPermitted)

theorem pinnedEgressAndBootPolicy :
    EgressGuarantee pinnedKernel testDestination KernelLinkMap.pinned.adoptedMacAddr :=
  pinnedExecution.1

theorem pinnedConfinementAndBootPreparation :
    ConfinementGuarantee pinnedKernel testDestination :=
  pinnedExecution.2.1

theorem pinnedIngressAndInterruptSafety : IngressGuarantee pinnedKernel :=
  pinnedExecution.2.2

end Kernel.Proofs.Internal
