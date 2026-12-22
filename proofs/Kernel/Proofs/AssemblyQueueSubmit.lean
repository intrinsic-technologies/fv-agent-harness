import Kernel.Proofs.AssemblyQueueDisable
import Kernel.Proofs.QueueBootAdminPages

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EgressRun
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false

theorem adminCqOfBoot {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}
    {sig : SignalSchedule} (hb : Booted pin w e b) : AdminCq w e sig b := by
  intro _ _ _ _ _ _ _ _ _ call ready out src
  obtain ⟨_,_,_,path,_,_,fr,_,sent⟩ := out.atBellCq call hb.2.1 ready src.tx
  exact src.adminSent hb path fr sent

end Kernel.Proofs.Direct.EgressRun
