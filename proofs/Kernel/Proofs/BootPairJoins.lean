import Kernel.Proofs.BootPair
import Kernel.Proofs.Checked.Preparation

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.GrubBoot (Suffix Joins)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
variable {w : InitialWorld} {source tail : PlatformEnv} {s : GrubBoot.State} {original : Ram}
  {x y model : PlatformState} {u v : BusCpu} {dev : BootNic} {sig : SignalSchedule} {k : Nat}
variable {start : PlatformState} {J : Relation}

theorem joins (rip : s.cpu.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.kernelEntryRip) (bars : s.pci.bars = GrubBoot.placed)
    (command : s.pci.command = 6) (suffix : Suffix source tail s) (hb : Booted pin w tail model)
    (device : bootNic c6iMetalLayout w.deviceMac w.nicMmioBase s.cpu.external = some dev)
    (initial : Rel w s dev.ram (actual source s dev) model)
    (rules : Rules w s source tail (actual source s dev) model) : Kernel.Proofs.Checked.GrubBoot.Joins pin w source s := by
  refine ⟨hb.1,rip,bars,command,tail,model,dev,suffix,hb.2.1,hb.2.2,device,?_⟩
  dsimp only
  intro signals k cov
  obtain ⟨J,rule⟩ := rules signals
  have h : Pairing w s source tail (actual source s dev) model (shiftSchedule s.index signals) J :=
    ⟨suffix,hb,initial,rule⟩
  obtain ⟨matched,rel,effects⟩ := h.run cov
  refine ⟨matched,rel.index,rel.tsc,rel.cursor,rel.nic,rel.trace,rel.cpu,rel.mem,rel.outside,?_⟩
  intro next
  obtain ⟨obs,stores,mmio⟩ := effects next
  obtain ⟨_,_,ret⟩ := rule.step (h.atBoundary cov) next (h.matched next).1
  exact ⟨obs,stores,mmio,_,_,ret.left.ram,ret.right.ram,
    fun _ hp => ret.bus.mem _ (declared_nic hp)⟩
end Kernel.Proofs.Direct.BootPair
