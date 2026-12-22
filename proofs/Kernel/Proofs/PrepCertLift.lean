import Kernel.Proofs.PrepCertTransport
import Kernel.Proofs.PrepNmi

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {w : InitialWorld} {l : Loader} {original : Ram} {e : PlatformEnv} {hw : Hardware}
variable {z : X86.State Unit} {s t : GrubBoot.State} {x : View} {Q : View → Prop} {n : Nat}

theorem Handle.permanent (he : EnvValid c6iMetalLayout e) : Handle w l original e hw := by
  intro v hb safe ctx active a b pending
  exact PrepNmi.roundtrip he hb safe ctx active a b pending

theorem Cert.liftAt (cert : Cert w l n (project s.cpu) Q) (he : EnvValid c6iMetalLayout e)
    (hb : Boundary e hw s.cpu) (safe : PrepPlan.Safe w l original s)
    (ctx : PrepNmi.Context false s.cpu) (stable : PrepJoin.stablePart s.cpu = z)
    (vector : PrepJoin.VectorBound s.cpu) (canon : beforeFetch z = z)
    (resumed : PrepJoin.afterReturn z = z) :
    PrepJoin.Stage e hw (PrepPlan.Safe w l original) s (Arrived w l original e hw z s Q) :=
  cert.run (Handle.permanent he) canon resumed (.start hb safe ctx stable vector) (.refl _)

theorem Cert.liftFrom (cert : Cert w l n x Q) (matchView : Matches x (project s.cpu))
    (he : EnvValid c6iMetalLayout e) (hb : Boundary e hw s.cpu)
    (safe : PrepPlan.Safe w l original s) (ctx : PrepNmi.Context false s.cpu)
    (fixed : PrepJoin.Fixed s.cpu) :
    PrepJoin.Stage e hw (PrepPlan.Safe w l original) s
      (Arrived w l original e hw (PrepJoin.initialized c6iMetalLayout) s Q) :=
  cert.run (Handle.permanent he) rfl rfl (.start hb safe ctx fixed.eq fixed.vector) matchView

theorem Cert.lift (cert : Cert w l n (project s.cpu) Q) (he : EnvValid c6iMetalLayout e)
    (hb : Boundary e hw s.cpu) (safe : PrepPlan.Safe w l original s)
    (ctx : PrepNmi.Context false s.cpu) (fixed : PrepJoin.Fixed s.cpu) :
    PrepJoin.Stage e hw (PrepPlan.Safe w l original) s
      (Arrived w l original e hw (PrepJoin.initialized c6iMetalLayout) s Q) :=
  cert.liftFrom (.refl _) he hb safe ctx fixed

theorem Retained.fixed
    (r : Retained w l original e hw (PrepJoin.initialized c6iMetalLayout) s t) :
    PrepJoin.Fixed t.cpu := ⟨r.stable,r.vector⟩

theorem Retained.backed (r : Retained w l original e hw z s t)
    {region : PhysRange} (h : Backed s.cpu.external region) : Backed t.cpu.external region :=
  fun p hp => r.present p (h p hp)

end Kernel.Proofs.Direct.PrepCert
