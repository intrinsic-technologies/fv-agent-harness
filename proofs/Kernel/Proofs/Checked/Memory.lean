import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.Checked.Dma
import Kernel.Proofs.Checked.InterruptSafety
import Kernel.Proofs.Checked.Interrupts
import Kernel.Spec.Guarantees.AwsInterruptProfile
import Kernel.Spec.PinnedKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Checked
open X86 X86.Machine X86.Helpers Kernel.Spec Kernel.Spec.Elf Kernel.Spec.Layout Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.World Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

def Ring3StepConfined (art : KernelArtifact) (prof : InterruptProfile) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState),
    Booted art w env b₀ →
    ∀ (k : Nat) (i : Fin 16), CoveredPrefix env sig b₀ (k + 1) →
      let b := traceWith env sig b₀ k
      let b' := traceWith env sig b₀ (k + 1)
      b.cpu.CPL = 3 →
      art.layout.activeSlotOfCR3 b.cpu.CR3 = some i →
      SystemRegistersEq b.cpu b'.cpu ∧
      Kernel.Proofs.Checked.Dma.stepConfined KernelLinkMap.pinned art w env sig b₀ k ∧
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
        let r₁ := Kernel.Proofs.Checked.Platform.step env b
        let r₂ := Kernel.Proofs.Checked.Platform.step env { b with cpu := { b.cpu with external := other } }
        StepResultAgreesOutside (HiddenFromSlot art i) r₁ r₂ ∧
        (AgreeOutside (HiddenSlotData art i) other b.cpu.external →
          AgreeOn (OtherSlotsPageTables art i) (stepResultRam r₁) (stepResultRam r₂)) ∧
        ∃ m n, retiredMemory env b = some m ∧
          retiredMemory env { b with cpu := { b.cpu with external := other } } = some n ∧
          AgreeOn (NicMemory art w) n m)

def Ring3DmaReadConfined (art : KernelArtifact) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState),
    Booted art w env b₀ →
    ∀ (k : Nat) (i : Fin 16) (other : Ram), CoveredPrefix env sig b₀ k →
      let b := steppedWith env sig b₀ k
      b.cpu.CPL = 3 →
      art.layout.activeSlotOfCR3 b.cpu.CR3 = some i →
      SameBacking other b.cpu.external →
      Kernel.Proofs.Checked.Tx.preserveOwed KernelLinkMap.pinned art w
        (traceWith env sig b₀) (obsWith env sig b₀) k other →
      Kernel.Spec.Guarantees.Tx.preserveOwedDestroy KernelLinkMap.pinned
        (traceWith env sig b₀) (obsWith env sig b₀) k other →
      AgreeOutside art.layout.nicDma.contains other b.cpu.external →
      (UserGap env b ↔ UserGap env { b with cpu := { b.cpu with external := other } }) ∧
      (CoveredPrefix env sig b₀ (k + 1) →
        ∃ c d o p,
          Kernel.Proofs.Checked.Platform.step env b = .next c o ∧
          Kernel.Proofs.Checked.Platform.step env { b with cpu := { b.cpu with external := other } } = .next d p ∧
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

structure MemoryConfinement (art : KernelArtifact) (prof : InterruptProfile) : Prop where
  ring3Step       : Ring3StepConfined art prof
  ring3Read       : Ring3ReadConfined art
  kernelImage     : KernelImageIntegrity art
  safety          : KernelSafety art
  noHang          : NoKernelHang art
  interruptsClear : InterruptMasking art
  protectedFiles  : ProtectedFileIntegrity art

def selectedMemoryConfinement : Prop :=
  MemoryConfinement Kernel.Proofs.selectedKernel awsInterruptProfile

end Kernel.Proofs.Checked
