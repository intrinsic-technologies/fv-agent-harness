import Harness.Spec.Platform.UserFrame
import Harness.Proofs.BusOutside

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.Device
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
open Harness.Spec.Runtime Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement
variable {r : KernelRun} {k n : Nat} {σ : Type} {b : Bus} {i : Fin 16}
  {action : Action σ} {d : Driver σ} {m : Monitor σ}

theorem fits {p : BitVec 64} (kernel : Kernel) (link : Attached (r.state n) b)
    (hit : b.cfg.writable p) : NicMemory large r.world p := by
  obtain ⟨c,real,config⟩ := actual kernel r n
  have eq : b.cfg = Boot.card r.world.deviceMac :=
    (congrArg NicState.cfg (link.nic.symm.trans real.nic)).trans config
  rw [eq] at hit
  rcases hit with dma | bar
  · exact .inl dma
  · refine .inr ?_
    rw [Boot.geometry r.boot.1]
    exact bar

theorem User.clean (kernel : Kernel) (proof : Confined) (u : User r n i)
    (link : Attached (r.state n) b) :
    ∀ mem, memory r.env (before r n) = some mem →
      Nic.Agree b.cfg (r.state n).cpu.external mem := by
  intro mem read x hit
  exact u.retired proof read x (fits kernel link hit)

theorem User.driven (kernel : Kernel) (proof : Confined) (u : User r n i)
    (sync : Synced m r n) (env : action.input = environment r.env m.bus.index)
    (empty : action.writes = []) (zero : action.count = 0) :
    Driven action m.bus r n := by
  apply quiet sync env (u.clean kernel proof sync.device) empty
  rw [prints_eq (scheduled kernel r n u.covered),
    (kernel.step r n u.covered).uart n (Nat.le_refl _) u.ring]
  exact zero

end JobChannel.HTTPS.Agent.Device
