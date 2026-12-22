import Kernel.Proofs.ScheduleRunBootPick
import Kernel.Proofs.RegistryPCPaging
import Kernel.Proofs.RegistryPCKernel
import Kernel.Proofs.RegistryPCReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

registry_pc SlotModel.Schedule.boot_to_restore
registry_pc SlotModel.Schedule.write_owner
registry_pc SlotModel.Schedule.test_current
registry_pc SlotModel.Schedule.root_call
registry_pc SlotModel.Schedule.segments_call
registry_pc SlotModel.Schedule.write_current

end Kernel.Proofs.Registry.PC

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
set_option autoImplicit false
set_option maxHeartbeats 300000

theorem boot_to_restore_plan {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {k : Nat} {b : PlatformState} {x : View} {pid : BitVec 32}
    (he : EnvValid c6iMetalLayout e) (ready : Ready w e b) (s : KernelState b)
    (pc : x.pc = 0x20815d) (sp : x.regs[4] = 0x123ffd0)
    (counters : RoleLoader.Counters x.ram pid)
    (run : memLoad x.ram (fieldAddr 0 688) 32 = 1) (mt : Matches x (view b)) :
    Resume.PlanCost e sig (Registry.PC.protect (KernelChecked w e sig)) 59 k b (fun _ c =>
      Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
      ∃ z, BootFx x z ∧ Matches z (view c)) :=
  Registry.PC.followKernel (kernelHandler he) ready s
    (Registry.PC.Checked.SlotModel.Schedule.boot_to_restore pc sp counters run) mt

end Kernel.Proofs.Direct.SlotModel.Schedule
