import Kernel.Proofs.PrepCertLift
import Kernel.Proofs.PrepRamCall
import Kernel.Proofs.PrepRamArrive
import Kernel.Proofs.PrepMapRead

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {w : InitialWorld} {l : Loader} {original : Ram} {e : PlatformEnv} {hw : Hardware}
variable {s t : GrubBoot.State} {x : View}

theorem callPrepareStage (he : EnvValid c6iMetalLayout e) (hb : Boundary e hw s.cpu)
    (safe : PrepPlan.Safe w l original s) (ctx : PrepNmi.Context false s.cpu)
    (fixed : PrepJoin.Fixed s.cpu) (hl : l.Valid w e s.cpu.external)
    (bank : Backed s.cpu.external ⟨0x100000,0x3ff00000⟩) (tags : PrepRam.Tags l s.cpu.external)
    (ip : s.cpu.RIP = 0x2074c4) (sp : s.cpu.GPR[4] = 0x123fff8)
    (ret : WordAt s.cpu.external 0x123fff8 0x20033a) :
    PrepJoin.Stage e hw (PrepPlan.Safe w l original) s (fun t =>
      Retained w l original e hw (PrepJoin.initialized c6iMetalLayout) s t ∧
      PrepRam.AtPrepare l s.cpu.external (project t.cpu)) := by
  have cert := PrepRam.callPrepare (x := project s.cpu) hl bank tags ip sp ret
  apply (cert.lift he hb safe ctx fixed).weaken
  intro t h
  obtain ⟨y,post,eq⟩ := h.out
  exact ⟨h.toRetained,post.transfer eq⟩

end Kernel.Proofs.Direct.PrepCert
