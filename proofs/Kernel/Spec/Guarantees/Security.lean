import Kernel.Spec.Guarantees.Interrupts
import Kernel.Spec.Guarantees.DmaStep

/-! Safety on each covered prefix includes its final state. Observations and postconditions range
over the transitions in the prefix. -/

namespace Kernel.Spec.Guarantees

open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement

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
      Tx.authority KernelLinkMap.pinned art w (traceWith env sig b₀) (obsWith env sig b₀) k
        (CoveredPrefix env sig b₀)

def MemoryFootprint (art : KernelArtifact) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState),
    Booted art w env b₀ →
    ∀ (k : Nat) (pa : BitVec 64), CoveredPrefix env sig b₀ k →
      (PhysicalMemory.read (traceWith env sig b₀ k).cpu.external pa).isSome →
      DeclaredMemory art w pa

/-- Not claimed: that the contents of any file stay secret; what
payload the service (slot 0) sends to the allowed destination; TLS or confidentiality and
integrity in transit; the absence of cache, speculation and timing side channels; which program
runs in which slot; cryptographic receive-sender provenance. -/
structure EgressContainment (art : KernelArtifact) : Prop where
  networkEgress     : NetworkEgressContainment art
  transmitAuthority : TransmitAuthority art
  memoryFootprint   : MemoryFootprint art

def Ring3StepConfined (art : KernelArtifact) (prof : InterruptProfile) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState),
    Booted art w env b₀ →
    ∀ (k : Nat) (i : Fin 16), CoveredPrefix env sig b₀ (k + 1) →
      let b := traceWith env sig b₀ k
      let b' := traceWith env sig b₀ (k + 1)
      b.cpu.CPL = 3 →
      art.layout.activeSlotOfCR3 b.cpu.CR3 = some i →
      SystemRegistersEq b.cpu b'.cpu ∧
      Dma.stepConfined KernelLinkMap.pinned art w env sig b₀ k ∧
      (∀ p v, (p, v) ∈ storesAt env (steppedWith env sig b₀ k) →
        (art.layout.slotRange i).contains p ∨
        (b'.cpu.CPL = 0 ∧ (TrapFrameBytes art.layout p ∨
          (NmiDeliveredAt env sig b₀ k ∧ NmiFrameBytes prof p)))) ∧
      ((b'.cpu.CPL = 3 ∧
          ∀ pa : BitVec 64,
            ¬ (art.layout.slotRange i).contains pa → ¬ NicMemory art w pa →
            PhysicalMemory.read b'.cpu.external pa = PhysicalMemory.read b.cpu.external pa) ∨
       (b'.cpu.CPL = 0 ∧ KernelGate art b'.cpu.RIP ∧
          ∀ pa : BitVec 64,
            ¬ (art.layout.slotRange i).contains pa →
            ¬ TrapFrameBytes art.layout pa →
            ¬ (NmiDeliveredAt env sig b₀ k ∧ (∃ j ≤ k, sig j = some .nmi) ∧
                NmiFrameBytes prof pa) →
            ¬ NicMemory art w pa →
            PhysicalMemory.read b'.cpu.external pa = PhysicalMemory.read b.cpu.external pa))

def Ring3HiddenReadConfined (art : KernelArtifact) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState),
    Booted art w env b₀ →
    ∀ (k : Nat) (i : Fin 16) (other : Ram), CoveredPrefix env sig b₀ k →
      let b := steppedWith env sig b₀ k
      b.cpu.CPL = 3 →
      art.layout.activeSlotOfCR3 b.cpu.CR3 = some i →
      SameBacking other b.cpu.external →
      AgreeOutside (HiddenFromSlot art i) other b.cpu.external →
      (UserGap env b ↔ UserGap env { b with cpu := { b.cpu with external := other } }) ∧
      (CoveredPrefix env sig b₀ (k + 1) →
        let r₁ := Platform.step env b
        let r₂ := Platform.step env { b with cpu := { b.cpu with external := other } }
        StepResultAgreesOutside (HiddenFromSlot art i) r₁ r₂ ∧
        (AgreeOutside (HiddenSlotData art i) other b.cpu.external →
          AgreeOn (OtherSlotsPageTables art i) (stepResultRam r₁) (stepResultRam r₂)))

def Ring3DmaReadConfined (art : KernelArtifact) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState),
    Booted art w env b₀ →
    ∀ (k : Nat) (i : Fin 16) (other : Ram), CoveredPrefix env sig b₀ k →
      let b := steppedWith env sig b₀ k
      b.cpu.CPL = 3 →
      art.layout.activeSlotOfCR3 b.cpu.CR3 = some i →
      SameBacking other b.cpu.external →
      Tx.preserveOwed KernelLinkMap.pinned art w
        (traceWith env sig b₀) (obsWith env sig b₀) k other →
      Tx.preserveOwedDestroy KernelLinkMap.pinned
        (traceWith env sig b₀) (obsWith env sig b₀) k other →
      AgreeOutside art.layout.nicDma.contains other b.cpu.external →
      (UserGap env b ↔ UserGap env { b with cpu := { b.cpu with external := other } }) ∧
      (CoveredPrefix env sig b₀ (k + 1) →
        ∃ c d o p,
          Platform.step env b = .next c o ∧
          Platform.step env { b with cpu := { b.cpu with external := other } } = .next d p ∧
          SameOutputs o p ∧
          c.stepNum = d.stepNum ∧ c.tsc = d.tsc ∧
          { c.cpu with external := d.cpu.external } = d.cpu ∧
          AgreeOutside art.layout.nicDma.contains c.cpu.external d.cpu.external)

def Ring3ReadConfined (art : KernelArtifact) : Prop :=
  Ring3HiddenReadConfined art ∧ Ring3DmaReadConfined art

def KernelImageIntegrity (art : KernelArtifact) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState),
    Booted art w env b₀ →
    ∀ k : Nat, CoveredPrefix env sig b₀ k →
      (∀ (pa : BitVec 64) (v : UInt8), ElfReadOnlyByte art.kernelBytes pa v →
        PhysicalMemory.read (traceWith env sig b₀ k).cpu.external pa = some v) ∧
      ((traceWith env sig b₀ k).cpu.CPL = 0 →
        ElfExecutableAddr art.kernelBytes (traceWith env sig b₀ k).cpu.RIP)

def KernelSafety (art : KernelArtifact) : Prop :=
  InterruptSafety art ∧
  ∀ (w : InitialWorld) (env : PlatformEnv) (b₀ : PlatformState),
    Booted art w env b₀ →
    ∃ k : Nat, CoveredPrefix env noSignals b₀ k ∧
      (traceState env b₀ k).cpu.CPL = 3 ∧
      art.layout.activeSlotOfCR3 (traceState env b₀ k).cpu.CR3 = some 0

def NoKernelHang (art : KernelArtifact) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv) (b₀ : PlatformState),
    Booted art w env b₀ →
    (∀ n, CoveredPrefix env noSignals b₀ n) →
    ∀ k : Nat,
      (∃ t, k ≤ t ∧
        (traceState env b₀ t).cpu.CPL = 3 ∧
        (art.layout.activeSlotOfCR3 (traceState env b₀ t).cpu.CR3).isSome) ∨
      (∀ horizon : Nat, ∃ t, horizon < t ∧
        (traceState env b₀ t).cpu.CPL = 0 ∧
        (traceState env b₀ t).cpu.RIP = art.idlePollRip)

def ProtectedFileIntegrity (art : KernelArtifact) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState),
    Booted art w env b₀ →
    ∀ (id : InodeId), ProtectedFile w id →
    ∀ (k : Nat) (pa : BitVec 64), CoveredPrefix env sig b₀ k → w.inPayload id pa →
      PhysicalMemory.read (traceWith env sig b₀ k).cpu.external pa =
        PhysicalMemory.read b₀.cpu.external pa

/-- Not claimed: coverage ends before the first tagged user gap. Cache, speculation and timing
channels, preemption fairness, starvation freedom across slots and multi-core SMP are not covered,
and the user binaries in each slot are not verified. -/
structure MemoryConfinement (art : KernelArtifact) (prof : InterruptProfile) : Prop where
  ring3Step       : Ring3StepConfined art prof
  ring3Read       : Ring3ReadConfined art
  kernelImage     : KernelImageIntegrity art
  safety          : KernelSafety art
  noHang          : NoKernelHang art
  interruptsClear : InterruptMasking art
  protectedFiles  : ProtectedFileIntegrity art

end Kernel.Spec.Guarantees
