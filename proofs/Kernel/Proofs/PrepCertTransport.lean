import Kernel.Proofs.PrepCertRun
import Kernel.Proofs.PrepMemoryPlaced

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {w : InitialWorld} {l : Loader} {original m : Ram} {e : PlatformEnv} {hw : Hardware}
variable {z : X86.State Unit} {s t : GrubBoot.State} {x y : View} {Q : View → Prop} {n : Nat}

theorem Retained.start (hb : Boundary e hw s.cpu) (safe : PrepPlan.Safe w l original s)
    (ctx : PrepNmi.Context false s.cpu) (stable : PrepJoin.stablePart s.cpu = z)
    (vector : PrepJoin.VectorBound s.cpu) : Retained w l original e hw z s s :=
  ⟨hb,ctx,safe,stable,vector,rfl,fun _ _ => rfl,rfl,rfl,fun _ hp => hp⟩

theorem Arrived.direction (h : Arrived w l original e hw z s Q t)
    (df : DirectionFlagClear s.cpu.RFLAGS) : DirectionFlagClear t.cpu.RFLAGS :=
  h.df.trans df

end Kernel.Proofs.Direct.PrepCert
