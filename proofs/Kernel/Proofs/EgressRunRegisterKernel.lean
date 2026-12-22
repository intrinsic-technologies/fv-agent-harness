import Kernel.Proofs.EgressRunRegisters
import Kernel.Proofs.RunServiceCpuFrame
import Kernel.Proofs.SlotModelKernel

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open NicBar (ConfigBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j : Nat} {x y : PlatformState} {o : StepObs}

private theorem outsideKernelWorkspace {p : Addr} (hp : ConfigBytes p) : ¬ SlotModel.Workspace p := by
  intro bad
  have := bad.bounds
  unfold ConfigBytes Window at hp
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem RegisterStep.kernel (check : SlotModel.KernelChecked w e sig k x y o) :
    RegisterStep e sig k x y o := by
  constructor
  · rw [check.live.quiet.2.2]
    intro _ hit
    contradiction
  rcases check with irq | ⟨_,ret⟩
  · apply RunService.cpu_frame irq.replays
    intro p v mem hp
    cases irq with
    | enter pause =>
      have frame := pause.trip.delivery.stores.mem_iff.mp
        (List.mem_map_of_mem (f := Prod.fst) mem)
      obtain ⟨n,hn,eq⟩ := List.mem_map.mp frame
      have := List.mem_range.mp hn
      change BitVec.ofNat 64 (0x1208fd8 + n) = p at eq
      rw [← eq] at hp
      unfold ConfigBytes Window at hp
      rw [addr_nat (by omega)] at hp
      omega
    | leave pause =>
      rw [pause.trip.restore.stores] at mem
      contradiction
  · obtain ⟨_,iss,_⟩ := ret.bus
    have frame := iss.frame
    rw [(raised_fields _ _).2.2.2.2.1] at frame
    exact ⟨_,iss.uniform.1.ram,frame.mono fun _ hp => outsideKernelWorkspace hp⟩

theorem Registered.kernel (h : Registered x)
    (path : Span e sig (SlotModel.KernelChecked w e sig) k x j y) : Registered y :=
  h.through path (fun step => .kernel step)

end Kernel.Proofs.Direct.EgressRun
