import Kernel.Proofs.PrepQuietReturn
import Kernel.Proofs.PrepPciExit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepQuiet
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {l : Loader} {h : Hardware}
variable {original before : Ram} {s t : GrubBoot.State}

theorem from_exit (hw : valid w) (he : EnvValid c6iMetalLayout e)
    (input : l.Valid w e before)
    (out : PrepMemory.Output w l e original (PrepCert.project s.cpu))
    (image : Frame PrepRam.Keep before s.cpu.external)
    (exit : PrepPci.Exit w e l h original s t) :
    PrepJoin.Stage e h (PrepPlan.Safe w l original) t (fun u =>
      Returned w e l h original before u ∨ (PrepPlan.Outcome w e l h original u ∧ ¬ h.Supported)) := by
  have ready := exit.ready
  exact after_pci hw he input out image
    ⟨ready.safe,ready.boundary,ready.ctx,ready.fixed,ready.upper,ready.back,ready.df,ready.flags⟩
    exit.sp exit.kept exit.out

end Kernel.Proofs.Direct.PrepQuiet
