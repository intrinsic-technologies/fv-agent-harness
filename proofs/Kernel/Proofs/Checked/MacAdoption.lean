import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.CheckedExecution
import Kernel.Spec.Guarantees.KernelImage
import Kernel.Spec.Guarantees.NicStatus
import Kernel.Spec.PinnedKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Checked
open X86 X86.Machine X86.Helpers Kernel.Spec Kernel.Spec.Elf Kernel.Spec.Layout Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

def MacAdoption (pin : KernelArtifact) (d : Destination) (addr : BitVec 64) : Prop :=
  let lm := KernelLinkMap.pinned
  KernelImage pin d ∧ addr.toNat + 6 ≤ canonicalMbiBase ∧
  (∀ i : Fin 6, c6iMetalLayout.kernelCode.contains (addr + BitVec.ofNat 64 i.val)) ∧
  PhysRange.disjoint ⟨addr, 6⟩ ⟨lm.filterCfgAddr, 24⟩ ∧
  ∀ w env b₀, Booted pin w env b₀ →
    ramReadBytes b₀.cpu.external addr 6 = zeroMac.toBytes ∧
    ∀ (sig : SignalSchedule) (n : Nat), CoveredPrefix env sig b₀ n →
      let state := traceWith env sig b₀
      let obs := obsWith env sig b₀
      let stores := fun k => storesAt env (steppedWith env sig b₀ k)
      let bytes := w.deviceMac.toBytes
      let active := nicActive (state n) {} ∨
        (CoveredPrefix env sig b₀ (n + 1) ∧
          (nicActive (state n) (obs n) ∨ nicActive (state (n + 1)) (obs n)))
      ramReadBytes (state n).cpu.external lm.filterCfgAddr 24 = d.bytes ∧
      (CoveredPrefix env sig b₀ (n + 1) → ∀ i : Fin 24, ∀ v, (lm.filterCfgAddr + BitVec.ofNat 64 i.val, v) ∉ stores n) ∧
      (∀ i : Fin 6,
        let a := addr + BitVec.ofNat 64 i.val
        let writes := (prefixEvents stores n).filter (fun pair => pair.1 == a)
        (writes = [] ∧ PhysicalMemory.read (state n).cpu.external a = some 0 ∨
          writes = [(a, baByte bytes i.val)] ∧
          PhysicalMemory.read (state n).cpu.external a = some (baByte bytes i.val)) ∧
        (CoveredPrefix env sig b₀ (n + 1) → ∀ v, (a, v) ∈ stores n →
          (state n).cpu.CPL = 0 ∧ w.deviceMac.isValidUnicast = true ∧
          (∃ j < n, ReportedMac w (state (j + 1)) ∧ (state j).nic.dev.adminHead = 1) ∧
          (∀ j ≤ n, (state j).cpu.CPL ≠ 3)) ∧
        (active → writes = [(a, baByte bytes i.val)])) ∧
      (active → w.deviceMac.isValidUnicast = true ∧
        ramReadBytes (state n).cpu.external addr 6 = bytes)

def selectedMacAdoption : Prop :=
  MacAdoption Kernel.Proofs.selectedKernel Kernel.Proofs.selectedDestination KernelLinkMap.pinned.adoptedMacAddr

end Kernel.Proofs.Checked
