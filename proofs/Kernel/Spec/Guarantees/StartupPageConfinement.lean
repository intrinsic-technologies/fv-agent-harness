import Kernel.Spec.Guarantees.AwsInterruptProfile
import Kernel.Spec.Guarantees.Interrupts
import Kernel.Spec.Guarantees.KernelImage
import Kernel.Spec.Guarantees.NicStatus
import Kernel.Spec.Guarantees.StartPage
import Kernel.Spec.PageTable

namespace Kernel.Spec.Guarantees.Definitions
open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees

def OtherSlotStep (env : PlatformEnv) (s : PlatformState) : Prop :=
  ∀ i : Fin 16, c6iMetalLayout.activeSlotOfCR3 s.cpu.CR3 = some i → i ≠ 0 →
    ∀ other : Ram,
      SameBacking other s.cpu.external →
      AgreeOutside privatePage.contains other s.cpu.external →
      StepResultAgreesOutside privatePage.contains (Platform.step env s)
        (Platform.step env { s with cpu := { s.cpu with external := other } })

/-- Confinement of the service startup page and clearing of the supervisor workspace.
The page carries a version and network address. This guarantee does not cover later
disclosures by slot 0 or cache, speculation and timing side channels. -/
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

end Kernel.Spec.Guarantees.Definitions
