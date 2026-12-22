import Kernel.Proofs.PrepJoinPci
import Kernel.Proofs.PrepMemory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepJoin
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {l : Loader} {hw : Hardware} {cpu : RamState}

theorem run (i : PrepPlan.Inputs w e l hw cpu) :
    Stage e hw (PrepPlan.Safe w l cpu.external) (PrepPlan.initial cpu)
      (Completed w e l hw cpu.external) := by
  apply (toLoader i).bind
  intro start a
  obtain ⟨_,prepare⟩ := a.prepare
  apply (PrepMemory.run i.world i.env a.input prepare a.ready a.pci a.high a.pool a.base).bind
  rintro s ⟨out,ready,pci⟩
  exact a.throughPci i.world i.env i.contract out ready pci

end Kernel.Proofs.Direct.PrepJoin
