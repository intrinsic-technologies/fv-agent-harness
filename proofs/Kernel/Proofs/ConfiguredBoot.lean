import Kernel.Proofs.ConfiguredImage
import Kernel.Proofs.BootImage

namespace Kernel.Proofs.Configured
open X86.Machine Kernel.Spec Kernel.Spec.Statement Kernel.Spec.Elf Kernel.Spec.Platform
open Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.PacketFilter
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {d : Destination} {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}

theorem validForFilter {cfg : FilterConfig} (hw : w.ValidFor c6iMetalLayout cfg)
    (next : FilterConfig) (mac : MacAddr) :
    InitialWorld.ValidFor c6iMetalLayout next {w with netCfg := effectiveFilter next mac, deviceMac := mac} :=
  ⟨⟨hw.1.layoutValid, hw.1.layoutIsC6iMetal, hw.1.nicMmioBaseValid, hw.1.serviceElfValid,
    hw.1.toolsElfValid, hw.1.controllerElfValid, hw.1.inodeIdsNodup,
    hw.1.inodePathsNodup, hw.1.dirsEmpty, hw.1.regularFilesValid, hw.1.regularFilesDisjoint⟩,
    hw.2.1, rfl, hw.2.2.2⟩

private def install (d : Destination) (w : InitialWorld) (e : PlatformEnv) (m : Ram) :=
  installWorldPayloads w (installBootPageTables w.layout
    (installBootTablesAndModules (configured d) w e (bootSecretKeyLen w) m).1)

private theorem start (d : Destination) (hw : w.ValidFor c6iMetalLayout d.filter)
    (e : PlatformEnv) :
    ∃ b, bootState (configured d) w e = some b ∧ b.nic.cfg.mac = w.deviceMac ∧
      b.nic.cfg.mmioBase = w.nicMmioBase ∧ b.nic.cfg.dma = c6iMetalLayout.nicDma ∧
      ∃ dev, bootNic w.layout w.deviceMac w.nicMmioBase (handoffRam w) = some dev ∧
        b.nic = dev.nic ∧ b.cpu.external = install d w e (loadSegments (configuredBytes d) dev.ram) := by
  obtain ⟨nic, hn, hm, bar, dma⟩ := boot_device (w := w) hw (handoffRam w)
  change bootNic w.layout w.deviceMac w.nicMmioBase (handoffRam w) = some nic at hn
  have hl : loadElf64 (configured d).kernelBytes w.layout.kernelCode nic.ram =
      some (loadSegments (configuredBytes d) nic.ram, KernelLinkMap.pinned.elfEntryPc) := by
    rw [hw.1.layoutIsC6iMetal]
    exact load d _
  refine ⟨entryState (configured d) w e (bootSecretKeyLen w)
    (install d w e (loadSegments (configuredBytes d) nic.ram)) nic.nic, ?_, hm, bar, dma, nic, hn, rfl, rfl⟩
  rw [boot_unfold, entry_decompose, hn, Option.bind_some, hl]
  rfl

theorem bootExists (d : Destination) (hw : w.ValidFor c6iMetalLayout d.filter)
    (he : EnvValid c6iMetalLayout e) : ∃ b, Booted (configured d) w e b := by
  obtain ⟨b,h,_⟩ := start d hw e
  exact ⟨b,hw,he,h⟩

end Kernel.Proofs.Configured
