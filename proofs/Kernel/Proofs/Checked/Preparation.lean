import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.CheckedExecution
import Kernel.Spec.GrubBoot.Preparation
import Kernel.Spec.Guarantees.KernelImage
import Kernel.Spec.PinnedKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Checked
open X86 X86.Machine X86.Helpers Kernel.Spec Kernel.Spec.Elf Kernel.Spec.Layout Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.World Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

namespace GrubBoot
open Kernel.Spec.GrubBoot

def Joins (art : KernelArtifact) (w : InitialWorld) (source : PlatformEnv) (s : State) : Prop :=
  w.ValidFor art.layout art.netCfg ∧
  s.cpu.RIP = art.kernelEntryRip ∧ s.pci.bars = placed ∧ s.pci.command = 6 ∧
  ∃ tail model dev, Suffix source tail s ∧ EnvValid art.layout tail ∧
    bootState art w tail = some model ∧
    bootNic art.layout w.deviceMac w.nicMmioBase s.cpu.external = some dev ∧
    let actual : PlatformState := {
        cpu := { s.cpu with external := dev.ram },
        nic := dev.nic, tsc := source.clock.sample s.index, stepNum := s.index }
    ∀ (signals : SignalSchedule) (k : Nat),
      let rest := shiftSchedule s.index signals
      let x := traceWith source rest actual k
      let y := traceWith tail rest model k
      CoveredPrefix source rest actual k →
      MatchedBoundary source actual tail model rest k ∧
      x.stepNum = s.index + y.stepNum ∧ x.tsc = y.tsc ∧ x.rxCursor = y.rxCursor ∧
      x.nic = y.nic ∧ x.cpu.traceEventsRev = y.cpu.traceEventsRev ++ s.cpu.traceEventsRev ∧
      x.cpu = { y.cpu with traceEventsRev := x.cpu.traceEventsRev, external := x.cpu.external } ∧
      AgreeOn (DeclaredMemory art w) x.cpu.external y.cpu.external ∧
      AgreeOutside (DeclaredMemory art w) x.cpu.external actual.cpu.external ∧
      (CoveredPrefix source rest actual (k + 1) →
        obsWith source rest actual k = obsWith tail rest model k ∧
        storesAt source (steppedWith source rest actual k) =
          storesAt tail (steppedWith tail rest model k) ∧
        (CpuNoMmioReads w tail (steppedWith tail rest model k) →
          CpuNoMmioReads w source (steppedWith source rest actual k)) ∧
        ∃ a b, retiredMemory source (steppedWith source rest actual k) = some a ∧
          retiredMemory tail (steppedWith tail rest model k) = some b ∧
          AgreeOn (NicMemory art w) a b)

def Preparation (art : KernelArtifact) : Prop :=
  let lm := KernelLinkMap.pinned
  art.layout = c6iMetalLayout ∧ art.kernelEntryRip = lm.kernelEntryPc ∧
  ∀ (w : InitialWorld) (env : PlatformEnv) (l : Loader) (h : Hardware) (cpu : X86.State Ram),
    w.ValidFor art.layout art.netCfg → EnvValid art.layout env →
    LongEntry art l env cpu → l.Valid w env cpu.external → h.Contract →
    let start : State := { cpu }
    (∀ sig n, ∃ s, Kernel.Spec.GrubBoot.run env h sig start n = some s ∧ s.cpu.CPL = 0 ∧
      ElfExecutableAddr art.kernelBytes s.cpu.RIP ∧
      PrefixRamPreserved art w l cpu.external s.cpu.external ∧
      (s.cpu.RIP = art.kernelEntryRip → h.Supported ∧ SourceScrubbed art w l s ∧
        Joins art (entryWorld w cpu.external s) env s) ∧
      (s.cpu.RIP = lm.faultHaltPc → s.pci.command = 0 ∧ s.pci.bars = resetBars)) ∧
    (h.Supported → ∃ n s, Kernel.Spec.GrubBoot.run env h noSignals start n = some s ∧
      PrefixRamPreserved art w l cpu.external s.cpu.external ∧
      SourceScrubbed art w l s ∧
      Joins art (entryWorld w cpu.external s) env s) ∧
    (¬ h.Supported → ∃ n s, Kernel.Spec.GrubBoot.run env h noSignals start n = some s ∧
      PrefixRamPreserved art w l cpu.external s.cpu.external ∧
      s.cpu.RIP = lm.faultHaltPc ∧ s.pci.command = 0 ∧ s.pci.bars = resetBars)

end GrubBoot

def BootPreparation (pin : KernelArtifact) (d : Destination) : Prop :=
  KernelImage pin d ∧ Kernel.Proofs.Checked.GrubBoot.Preparation pin

def selectedBootPreparation : Prop :=
  BootPreparation Kernel.Proofs.selectedKernel Kernel.Proofs.selectedDestination

end Kernel.Proofs.Checked
