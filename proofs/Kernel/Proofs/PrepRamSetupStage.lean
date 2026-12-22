import Kernel.Proofs.PrepRamStack
import Kernel.Proofs.PrepRamKeep
import Kernel.Proofs.PrepCertLift

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepRam
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem setupStage {w : InitialWorld} {l : Loader} {original : Ram} {e : PlatformEnv}
    {hw : Hardware} {s : GrubBoot.State} (he : EnvValid c6iMetalLayout e)
    (hb : PrepCert.Boundary e hw s.cpu) (safe : PrepPlan.Safe w l original s)
    (ctx : PrepNmi.Context false s.cpu) (fixed : PrepJoin.Fixed s.cpu)
    (bank : Backed s.cpu.external ⟨0x100000,0x3ff00000⟩)
    (df : DirectionFlagClear s.cpu.RFLAGS)
    (ip : s.cpu.RIP = 0x200355) (sp : s.cpu.GPR[4] = 0x1240000) :
    PrepJoin.Stage e hw (PrepPlan.Safe w l original) s (fun t =>
      PrepCert.Retained w l original e hw (PrepJoin.initialized c6iMetalLayout) s t ∧
      AtClear s.cpu.external s.cpu.GPR[0] t) := by
  have cert := setupStack (w := w) (l := l) (x := PrepCert.project s.cpu) bank ip sp
  apply (cert.lift he hb safe ctx fixed).weaken
  intro t arrived
  obtain ⟨y,post,view⟩ := arrived.out
  exact ⟨arrived.toRetained,post.transfer view arrived.fixed (arrived.direction df)
    (arrived.backed bank)⟩

end Kernel.Proofs.Direct.PrepRam
