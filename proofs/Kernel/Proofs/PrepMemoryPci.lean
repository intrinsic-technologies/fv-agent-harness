import Kernel.Proofs.PrepMemoryArrive
import Kernel.Proofs.PrepPciReady
import Kernel.Proofs.PrepQuietOutput

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {m original : Ram}
variable {device : Hardware} {s t : GrubBoot.State} {n : Nat}

theorem pci_ready (start : PrepQuiet.Ready w e l device original s)
    (done : PrepCert.Retained w l original e device (PrepJoin.initialized c6iMetalLayout) s t) :
    PrepPci.Ready w e l device original t :=
  ⟨⟨done.safe,done.context,done.fixed,fun i hi => (done.upper i hi).trans (start.upper i hi),
    done.backed start.bank⟩,done.boundary,done.df.trans start.df,done.flags.trans start.flags⟩

theorem Written.toPci (cert : PrepCert.Cert w l n (PrepCert.project s.cpu) (Written w l e m))
    (hw : valid w) (he : EnvValid c6iMetalLayout e) (h : l.Valid w e m)
    (ready : PrepQuiet.Ready w e l device original s) (pci : s.pci = {})
    (pool : Frame c6iMetalLayout.ramfsPool.contains original m) :
    PrepJoin.Stage e device (PrepPlan.Safe w l original) s (fun t =>
      AtPci w l e original m (PrepCert.project t.cpu) ∧
      PrepPci.Ready w e l device original t ∧ t.pci = {}) := by
  apply (Written.stage cert hw h pool he ready.boundary ready.safe ready.context ready.fixed).weaken
  intro t out
  exact ⟨out.2,pci_ready ready out.1,out.1.pci.trans pci⟩

end Kernel.Proofs.Direct.PrepMemory
