import Kernel.Proofs.Checked.Ingress
import Kernel.Proofs.RunIngress

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
variable {w : InitialWorld} {e : PlatformEnv} {rx : Rx} {sig : SignalSchedule}
variable {b x y : PlatformState} {k : Nat} {I : Invariant} {t u : BusCpu}
variable {J : Strengthening}

theorem isolation (run : InductiveRun I) (law : Local I J) : Kernel.Proofs.Checked.selectedIngressIsolation := by
  intro w e sig rx n b hb handling cov
  obtain ⟨bound,outputs,pairs⟩ :=
    (simulation run law hb handling sig).run (run.safe.boundary hb sig) cov
  refine ⟨bound,?_⟩
  intro k hk
  have h := pairs k hk
  exact ⟨fun i a ha => h.ram.1 a (slot_public i ha),h.ring,h.clockL.trans h.clockR.symm,
    h.nic,h.indexL.trans h.indexR.symm,h.cursor,
    fun user => h.user (user.elim id (fun h3 => h.ring.trans h3)),
    h.ram.1,h.ram.2,outputs k⟩
end Kernel.Proofs.Direct.RunIngress
