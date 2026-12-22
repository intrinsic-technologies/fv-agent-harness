import Kernel.Proofs.IngressRunCold
import Kernel.Proofs.LiveCertificateReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {e : PlatformEnv} {rx : Rx} {sig : SignalSchedule}
  {b c x y : PlatformState} {i k n : Nat} {o : StepObs} {J : Strengthening}
  {Q : View → Prop} {R : Resume.Post}

theorem Cold.At.ready (a : Cold.At w e sig b i x) : Live.Ready w e x :=
  let ready := a.reached.hb
  ⟨ready.toCpuBoundary,a.context,Service.cold_precise ready.world ready.cold,
    ready.cold.dma,ready.cold.bar⟩

end Kernel.Proofs.Direct.RunIngress
