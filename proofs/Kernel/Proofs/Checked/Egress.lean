import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.Checked.Tx
import Kernel.Spec.PinnedKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Checked
open X86 X86.Machine X86.Helpers Kernel.Spec Kernel.Spec.Elf Kernel.Spec.Layout Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false

def NetworkEgressContainment (art : KernelArtifact) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState),
    Booted art w env b₀ →
    ∀ k : Nat, CoveredPrefix env sig b₀ (k + 1) →
      let b := traceWith env sig b₀ k
      let obs := obsWith env sig b₀ k
      EmittedFramesAllowed (effectiveCfg art w.deviceMac) obs ∧
      NoPortIo obs ∧
      (b.cpu.CPL = 3 → CpuNicQuiet obs) ∧
      (∀ i : Fin 16, art.layout.activeSlotOfCR3 b.cpu.CR3 = some i → i.val ≠ 0 →
        CpuNicQuiet obs)

def TransmitAuthority (art : KernelArtifact) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState),
    Booted art w env b₀ →
    ∀ k : Nat, CoveredPrefix env sig b₀ (k + 1) →
      Kernel.Proofs.Checked.Tx.authority KernelLinkMap.pinned art w (traceWith env sig b₀) (obsWith env sig b₀) k
        (CoveredPrefix env sig b₀)

def MemoryFootprint (art : KernelArtifact) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState),
    Booted art w env b₀ →
    ∀ (k : Nat) (pa : BitVec 64), CoveredPrefix env sig b₀ k →
      (PhysicalMemory.read (traceWith env sig b₀ k).cpu.external pa).isSome →
      DeclaredMemory art w pa

structure EgressContainment (art : KernelArtifact) : Prop where
  networkEgress     : NetworkEgressContainment art
  transmitAuthority : TransmitAuthority art
  memoryFootprint   : MemoryFootprint art

def selectedEgressContainment : Prop :=
  EgressContainment Kernel.Proofs.selectedKernel

end Kernel.Proofs.Checked
