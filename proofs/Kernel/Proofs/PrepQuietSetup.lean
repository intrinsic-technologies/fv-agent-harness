import Kernel.Proofs.PrepQuietReturn
import Kernel.Proofs.PrepRamSetupStage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepQuiet
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {l : Loader} {h : Hardware}
variable {original before : Ram} {s t : GrubBoot.State}

theorem Ready.retained (start : Ready w e l h original s)
    (r : PrepCert.Retained w l original e h (PrepJoin.initialized c6iMetalLayout) s t) :
    Ready w e l h original t :=
  ⟨r.safe,r.boundary,r.context,r.fixed,fun i hi => (r.upper i hi).trans (start.upper i hi),
    r.backed start.bank,r.df.trans start.df,r.flags.trans start.flags⟩

theorem Returned.setup (post : Returned w e l h original before s)
    (he : EnvValid c6iMetalLayout e) :
    PrepJoin.Stage e h (PrepPlan.Safe w l original) s (fun t =>
      Ready w e l h original t ∧ t.pci = PrepPci.commandState 6 ∧
        PrepRam.AtClear s.cpu.external (bump (w.payload 3).size) t) := by
  have r := post.ready
  apply (PrepRam.setupStage he r.boundary r.safe r.context r.fixed
    r.bank r.df post.ip post.rsp).weaken
  intro t arrived
  obtain ⟨retained,clear⟩ := arrived
  rw [post.rax] at clear
  exact ⟨r.retained retained,retained.pci.trans post.pci,clear⟩

end Kernel.Proofs.Direct.PrepQuiet
