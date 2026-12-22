import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.Checked.FirstUser
import Kernel.Proofs.Checked.OtherSlotStep
import Kernel.Spec.Guarantees.AwsInterruptProfile
import Kernel.Spec.Guarantees.KernelImage
import Kernel.Spec.Guarantees.NicStatus
import Kernel.Spec.Guarantees.StartPage
import Kernel.Spec.PinnedKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Checked
open X86 X86.Machine X86.Helpers Kernel.Spec Kernel.Spec.Elf Kernel.Spec.Layout Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.World Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

def StartupPageConfinement (pin : KernelArtifact) (d : Destination) : Prop :=
  let lm := KernelLinkMap.pinned
  KernelImage pin d ∧
  ∀ w env b₀, Booted pin w env b₀ →
    ∀ (sig : SignalSchedule) (n : Nat), CoveredPrefix env sig b₀ n →
      let state := traceWith env sig b₀
      let obs := obsWith env sig b₀
      let s := state n
      (s.cpu.CPL = 3 → ∃ i, c6iMetalLayout.activeSlotOfCR3 s.cpu.CR3 = some i ∧
        userMappingsConfined s i) ∧
      ((∃ j ≤ n, (state j).cpu.CPL = 3) →
        ramReadBytes s.cpu.external bootScratch.base bootScratch.size = littleEndianBytes 0 4096 ∧
        (∀ i : Fin 16, c6iMetalLayout.activeSlotOfCR3 s.cpu.CR3 = some i → i ≠ 0 →
          GapIndependent env (steppedWith env sig b₀ n) privatePage.contains) ∧
        (CoveredPrefix env sig b₀ (n + 1) → OtherSlotStep env (steppedWith env sig b₀ n))) ∧
      (FirstUser state n →
        (∀ k < n, ¬ NmiDeliveredAt env sig b₀ k →
          ∀ pa v, (pa, v) ∈ storesAt env (steppedWith env sig b₀ k) →
            awsInterruptProfile.nmiStack.contains pa →
            lm.isPrivateIst2ScrubPc (state k).cpu.RIP ∧
            NmiFrameBytes awsInterruptProfile pa ∧ v = 0) ∧
        c6iMetalLayout.activeSlotOfCR3 s.cpu.CR3 = some 0 ∧ serviceStartPageMapped s ∧
        (∀ i, userMappingsConfined s i) ∧
        (∃ online, PublishedStatus state obs n online ∧
          ramReadBytes s.cpu.external privatePage.base 4096 =
            startPage w.deviceMac online))

def selectedStartupPageConfinement : Prop :=
  StartupPageConfinement Kernel.Proofs.selectedKernel Kernel.Proofs.selectedDestination

end Kernel.Proofs.Checked
