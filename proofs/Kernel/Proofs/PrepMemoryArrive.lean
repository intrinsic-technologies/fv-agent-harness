import Kernel.Proofs.PrepMemorySaved
import Kernel.Proofs.PrepRamKeep
import Kernel.Proofs.PrepCertLift

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {l : Loader} {x y : View} {e : PlatformEnv} {m original : Ram}
variable {device : Hardware} {s t : GrubBoot.State} {n : Nat}

theorem Written.keep (done : Written w l e m x) (hw : valid w) (h : l.Valid w e m) :
    Frame PrepRam.Keep m x.ram :=
  PrepRam.prepared_keep hw h (done.image.mono fun _ hp => hp.stack)

variable [Kernel.Proofs.NetworkConfig]

structure AtPci (w : InitialWorld) (l : Loader) (e : PlatformEnv) (original m : Ram)
    (y : View) : Prop extends Output w l e original y where
  keep : Frame PrepRam.Keep m y.ram

theorem Written.transfer (done : Written w l e m x) (hw : valid w) (h : l.Valid w e m)
    (pool : Frame c6iMetalLayout.ramfsPool.contains original m) (eq : PrepCert.Matches x y) :
    AtPci w l e original m y :=
  ⟨(done.output hw h pool).survives h eq.pc eq.regs eq.mem,
    (done.keep hw h).trans (eq.mem.mono fun _ hp => hp.1)⟩

theorem Written.stage (cert : PrepCert.Cert w l n (PrepCert.project s.cpu) (Written w l e m))
    (hw : valid w) (h : l.Valid w e m) (pool : Frame c6iMetalLayout.ramfsPool.contains original m)
    (he : EnvValid c6iMetalLayout e) (hb : PrepCert.Boundary e device s.cpu)
    (safe : PrepPlan.Safe w l original s) (ctx : PrepNmi.Context false s.cpu)
    (fixed : PrepJoin.Fixed s.cpu) :
    PrepJoin.Stage e device (PrepPlan.Safe w l original) s (fun t =>
      PrepCert.Retained w l original e device (PrepJoin.initialized c6iMetalLayout) s t ∧
      AtPci w l e original m (PrepCert.project t.cpu)) := by
  apply (cert.lift he hb safe ctx fixed).weaken
  intro t h'
  obtain ⟨y,done,eq⟩ := h'.out
  exact ⟨h'.toRetained,done.transfer hw h pool eq⟩

end Kernel.Proofs.Direct.PrepMemory
