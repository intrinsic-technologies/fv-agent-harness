import Kernel.Spec.Guarantees.Configured

set_option autoImplicit false

namespace Kernel.Proofs

open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

def ReadyWrites (d : Destination) : Prop :=
  ∀ {w : Kernel.Spec.World.InitialWorld} {e : Kernel.Spec.Platform.PlatformEnv}
    {sig : Kernel.Spec.Execution.SignalSchedule} {b₀ : Kernel.Spec.Platform.PlatformState}
    {k : Nat},
    Booted (configured d) w e b₀ →
    (∀ t, e.uartStatus t = 0x60) →
    (Kernel.Spec.Execution.traceWith e sig b₀ k).cpu.CPL = 3 →
    prefixEvents (fun j => (Kernel.Spec.Execution.obsWith e sig b₀ j).uartWrites) k ≠ []

def ReachesUser (a : Kernel.Spec.Statement.KernelArtifact) : Prop :=
  ∀ {w : Kernel.Spec.World.InitialWorld} {env : Kernel.Spec.Platform.PlatformEnv}
    {initial : Kernel.Spec.Platform.PlatformState}, Booted a w env initial →
    ∃ (sig : Kernel.Spec.Execution.SignalSchedule) (t : Nat),
      Kernel.Spec.Execution.CoveredPrefix env sig initial (t + 1) ∧
      (Kernel.Spec.Execution.traceWith env sig initial t).cpu.CPL = 3

def ExecutionProperties (d : Destination) : Prop :=
  ConfiguredGuarantees d ∧ ReadyWrites d ∧ ReachesUser (configured d)

class NetworkConfig where
  destination : Destination

abbrev selectedDestination [config : NetworkConfig] : Destination := config.destination

noncomputable abbrev selectedKernel [NetworkConfig] := configured selectedDestination

end Kernel.Proofs

namespace Kernel.Spec.Guarantees

variable [Kernel.Proofs.NetworkConfig]

open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions

def selectedEgressGuarantee : Prop :=
  EgressGuarantee Kernel.Proofs.selectedKernel Kernel.Proofs.selectedDestination KernelLinkMap.pinned.adoptedMacAddr

def selectedConfinementGuarantee : Prop :=
  ConfinementGuarantee Kernel.Proofs.selectedKernel Kernel.Proofs.selectedDestination

def selectedIngressGuarantee : Prop :=
  IngressGuarantee Kernel.Proofs.selectedKernel

def selectedEgressContainment : Prop :=
  EgressContainment Kernel.Proofs.selectedKernel

def selectedMemoryConfinement : Prop :=
  MemoryConfinement Kernel.Proofs.selectedKernel awsInterruptProfile

def selectedIngressRobustness : Prop :=
  IngressRobustness Kernel.Proofs.selectedKernel awsInterruptProfile

def selectedIngressIsolation : Prop :=
  IngressIsolation Kernel.Proofs.selectedKernel awsInterruptProfile

def selectedNetworkTransportIsolation : Prop :=
  ∀ sig : SignalSchedule, NetworkTransportIsolation Kernel.Proofs.selectedKernel sig

def selectedBootPreparation : Prop :=
  BootPreparation Kernel.Proofs.selectedKernel Kernel.Proofs.selectedDestination

def selectedMacAdoption : Prop :=
  MacAdoption Kernel.Proofs.selectedKernel Kernel.Proofs.selectedDestination KernelLinkMap.pinned.adoptedMacAddr

def selectedStartupPageConfinement : Prop :=
  StartupPageConfinement Kernel.Proofs.selectedKernel Kernel.Proofs.selectedDestination

def selectedBootConsolePolicy : Prop :=
  BootConsolePolicy Kernel.Proofs.selectedKernel Kernel.Proofs.selectedDestination

def selectedDeviceConfinement : Prop :=
  DeviceConfinement Kernel.Proofs.selectedKernel

def selectedUserCopyConfinement : Prop :=
  ∀ sig : SignalSchedule,
    UserCopyConfinement Kernel.Proofs.selectedKernel awsInterruptProfile sig

def selectedPostGrubIngress : Prop :=
  PostGrubIngress Kernel.Proofs.selectedKernel

end Kernel.Spec.Guarantees
