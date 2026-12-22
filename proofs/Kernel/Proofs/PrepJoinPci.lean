import Kernel.Proofs.PrepJoinExit
import Kernel.Proofs.PrepMemoryPci
import Kernel.Proofs.PrepPci

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepJoin
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {l : Loader} {hw : Hardware}
variable {m : Ram} {start s : GrubBoot.State}

theorem AtLoader.throughPci (a : AtLoader w e l hw m start)
    (world : valid w) (env : EnvValid c6iMetalLayout e) (hc : hw.Contract)
    (out : PrepMemory.AtPci w l e m start.cpu.external (PrepCert.project s.cpu))
    (ready : PrepPci.Ready w e l hw m s) (pci : s.pci = {}) :
    Stage e hw (PrepPlan.Safe w l m) s (Completed w e l hw m) := by
  apply (PrepPci.run world env hc ready out.pc out.sp out.bp out.key out.ret pci).bind
  intro t exit
  exact a.afterPci world env out.toOutput out.keep exit

end Kernel.Proofs.Direct.PrepJoin
