import Kernel.Proofs.DmaRunPollInputs
import Kernel.Proofs.RunServiceCpuFrame
import Kernel.Proofs.RunServiceReplayed
import Kernel.Proofs.SlotModelKernel

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {x y : PlatformState} {k : Nat} {o : StepObs}

private theorem poll_low {p : Addr} (hp : c6iMetalLayout.nicDma.contains p ∨ NicBar.ConfigBytes p) :
    0x1600000 ≤ p.toNat := by
  rcases hp with dma | config
  · exact dma.1
  · unfold NicBar.ConfigBytes Window at config
    omega

variable [Kernel.Proofs.NetworkConfig]

theorem AcqCheck.replayed (irq : RunService.Replayed w e sig k x y o) :
    AcqCheck e sig k x y o := by
  refine ⟨irq.1.live.quiet.2.2,RunService.cpu_frame irq.2 ?_⟩
  intro p u mem hp
  have low := poll_low hp
  cases irq.1 with
  | enter pause =>
    have frame := pause.trip.delivery.stores.mem_iff.mp
      (List.mem_map_of_mem (f := Prod.fst) mem)
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp frame
    have bound := List.mem_range.mp hi
    change BitVec.ofNat 64 (0x1208fd8 + i) = p at eq
    rw [addr_eq,addr_nat (by omega)] at eq
    omega
  | leave pause =>
    rw [pause.trip.restore.stores] at mem
    contradiction

theorem AcqCheck.kernel (chk : SlotModel.KernelChecked w e sig k x y o) :
    AcqCheck e sig k x y o := by
  have log := chk.replays
  rcases chk.checked with irq | ⟨_,hit⟩
  · exact .replayed (w := w) ⟨irq,log⟩
  obtain ⟨_,issue,_⟩ := hit.bus
  have fr := issue.frame
  rw [(raised_fields _ _).2.2.2.2.1] at fr
  refine ⟨hit.tracked.quiet.2.2,_,issue.uniform.1.ram,fr.mono ?_⟩
  intro p hp
  apply SlotModel.Workspace.device hit.before.world
  rcases hp with dma | cfg
  · exact .inl dma
  · right
    rw [nic_addr hit.before.world,← Service.bar_base x.nic.cfg]
    exact NicBar.ConfigBytes.bar x.nic.cfg cfg

end Kernel.Proofs.Direct.DmaRun
