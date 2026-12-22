import Kernel.Proofs.PrepQuietLow
import Kernel.Proofs.PrepQuietOutput
import Kernel.Proofs.PrepCertLift

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepQuiet
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {l : Loader} {h : Hardware}
variable {m : Ram} {s : GrubBoot.State}

theorem resume (hw : valid w) (he : EnvValid c6iMetalLayout e) (ready : Ready w e l h m s)
    (ip : s.cpu.RIP = 0x20aad8) (sp : s.cpu.GPR[4] = 0x123fef0)
    (rax : s.cpu.GPR[0] = bump (w.payload 3).size)
    (fetch : memLoad s.cpu.external 0x123fff8 64 = 0x20034b) :
    PrepJoin.Stage e h (PrepPlan.Safe w l m) s (Passed w e l h m s) := by
  have cert := success (x := PrepCert.project s.cpu) (l := l)
    hw ready.bank fetch ⟨ip,sp,rax,rfl⟩
  apply (cert.lift he ready.boundary ready.safe ready.context ready.fixed).weaken
  intro t arrived
  obtain ⟨y,result,actual⟩ := arrived.out
  exact Passed.of_matches ready arrived.safe arrived.boundary arrived.context arrived.fixed
    arrived.upper arrived.df arrived.flags arrived.pci result actual

theorem halt_cleared (he : EnvValid c6iMetalLayout e) (ready : Ready w e l h m s)
    (ip : s.cpu.RIP = 0x20ae4e) (sp : s.cpu.GPR[4] = 0x123fef0)
    (fetch : memLoad s.cpu.external 0x123fff8 64 = 0x20034b)
    (reset : PrepPlan.Reset s) (unsupported : ¬ h.Supported) :
    PrepJoin.Stage e h (PrepPlan.Safe w l m) s (fun t =>
      PrepPlan.Outcome w e l h m t ∧ ¬ h.Supported ∧
      LoaderSpan.Zeroed t.cpu.external bootScratch) := by
  have cert := reject (x := PrepCert.project s.cpu) (w := w) (l := l)
    ready.bank ip sp fetch
  apply (cert.lift he ready.boundary ready.safe ready.context ready.fixed).weaken
  intro t arrived
  obtain ⟨y,result,actual⟩ := arrived.out
  exact Halted.of_matches reset unsupported arrived.pci result actual

theorem halt (_hw : valid w) (he : EnvValid c6iMetalLayout e) (ready : Ready w e l h m s)
    (ip : s.cpu.RIP = 0x20ae4e) (sp : s.cpu.GPR[4] = 0x123fef0)
    (fetch : memLoad s.cpu.external 0x123fff8 64 = 0x20034b)
    (reset : PrepPlan.Reset s) (unsupported : ¬ h.Supported) :
    PrepJoin.Stage e h (PrepPlan.Safe w l m) s
      (fun t => PrepPlan.Outcome w e l h m t ∧ ¬ h.Supported) :=
  (halt_cleared he ready ip sp fetch reset unsupported).weaken
    fun out => ⟨out.1,out.2.1⟩

end Kernel.Proofs.Direct.PrepQuiet
