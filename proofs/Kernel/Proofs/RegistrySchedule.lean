import Kernel.Proofs.RegistryPrivate
import Kernel.Proofs.RoleLoaderHandoff
import Kernel.Proofs.ScheduleRunTrap
import Kernel.Proofs.ScheduleRunSanitize
import Kernel.Proofs.ScheduleRunIret
import Kernel.Proofs.NicBarLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Direct
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState} {m : Ram}
  {x y z : View} {i : Fin 16} {ip sp fl : Addr} {s : TraceStates} {k : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem BootMemory.handoff (h : BootMemory x.ram) (post : RoleLoader.Handoff x y)
    (old : UserMap.Mapped x.ram 0 0x103ef0000) : ServiceInput y.ram := by
  refine ⟨post.files,⟨post.slots h.toSlotMemory,h.exceptions.frame (post.frame.mono ?_)⟩,
    post.mapped old⟩
  intro a ha
  have := exception_bounds ha
  apply RoleLoader.PipeKeep.high (by omega)
  unfold Window
  omega

open Direct.Schedule.UserReturn in
theorem ServiceInput.iret (h : ServiceInput b.cpu.external) (ready : SlotModel.Ready w e b)
    (he : EnvValid c6iMetalLayout e) (clear : ¬ Resume.Pending b)
    (pc : b.cpu.RIP = 0x2071c6) (atRet : AtReturn (input e b) ip sp fl)
    (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 0)
    (current : memLoad b.cpu.external 0x20d1f0 32 = 0) :
    let t := leave (input e b) ip sp fl
    let c := (complete e b t).1
    BusStep e b t ∧ c.cpu.CPL = 3 ∧ c.cpu.CR3 = c6iMetalLayout.slotPml4 0 ∧
    memLoad c.cpu.external 0x20d1f0 32 = 0 ∧ ServiceInput c.cpu.external ∧
    Present c.cpu.external ∧ InterruptFrame.Backed c.cpu.external := by
  letI : Bindings := bindAt e b
  let t := leave (input e b) ip sp fl
  let c := (complete e b t).1
  have step : BusStep e b t :=
    iret_step (ready.cpuInput clear) pc atRet (InterruptBuffer.ordered he b.tsc)
  have same : retiredMemory e b = some b.cpu.external := step.ram
  have base : Frame Inputs b.cpu.external c.cpu.external :=
    device_frame_on step.retire same ready.dma ready.bar
      (fun a ha => NicBar.regionOutside ready.world a (.inl (.inr (.inr ha))))
  have user : Frame serviceBytes b.cpu.external c.cpu.external :=
    device_frame_on step.retire same ready.dma ready.bar
      (fun _ ha => (service_fixed ready.world ha).2.1)
  refine ⟨step,rfl,root,(base.load (n := 32) ?_).trans current,h.frame user,?_,?_⟩
  · exact (by direct_bounds : Inside Inputs 0x20d1f0 4)
  · intro a ha
    rw [base a ha]
    exact ready.present a ha
  · exact ready.backed.frame (device_frame_on step.retire same ready.dma ready.bar
      fun _ => InterruptFrame.off_nic ready.world)

end Kernel.Proofs.Registry
