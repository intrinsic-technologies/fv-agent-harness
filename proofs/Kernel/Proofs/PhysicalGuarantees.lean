import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.CheckedRingHidden
import Kernel.Proofs.CheckedRingStep
import Kernel.Proofs.CheckedSafety
import Kernel.Proofs.PhysicalBoot
import Kernel.Proofs.PhysicalDevice
import Kernel.Proofs.PhysicalTransport
import Kernel.Proofs.PostGrubIngress
import Kernel.Proofs.UserCopyTrace
import Kernel.Proofs.CheckedClaims

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Refinement
open Kernel.Spec.Guarantees Kernel.Spec.PinnedKernel

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem robustness (p : Replays) (ref : Checked.selectedIngressRobustness)
    (eg : selectedEgressContainment) (iso : selectedIngressIsolation) :
    selectedIngressRobustness := by
  refine ⟨p.interrupts ref.interrupts eg,?_⟩
  intro w e sig rx n b boot same cov
  obtain ⟨pair,states⟩ := iso w e sig rx n b boot same cov
  refine ⟨pair,fun k lt => ?_⟩
  exact (states k (Nat.le_of_lt lt)).2.2.2.2.2.2.2.2.2 lt

theorem guaranteesOfChecked (ref : Checked.Results) (guards : GuardRule)
    (dma : Ring3DmaReadConfined Kernel.Proofs.selectedKernel) (sites : Direct.CopyGuard.Coverage) :
    selectedEgressGuarantee ∧ selectedConfinementGuarantee ∧ selectedIngressGuarantee := by
  have p : Replays := guards.replays
  have eg := p.egress ref.egress (p.transmit ref.egress.transmitAuthority)
  have mem := p.memory ref.memory (p.ringStep ref.memory.ring3Step)
    ⟨p.ringHidden ref.memory.ring3Read.1, dma⟩
  have boot := p.boot ref.boot
  have iso := p.isolation ref.isolation
  have copy := sites.release (fun hb _ cov => (p.matchRun hb).state cov)
  have mac := p.mac ref.mac
  exact ⟨⟨mac.1, eg, mac, p.console ref.console⟩,
    ⟨mem, p.transport ref.transport, p.startupPageConfinement ref.startupPageConfinement, boot, guards.device, copy⟩,
    ⟨robustness p ref.ingress eg iso, iso, Direct.postGrubIngress boot iso⟩⟩

end Kernel.Proofs.Refinement
