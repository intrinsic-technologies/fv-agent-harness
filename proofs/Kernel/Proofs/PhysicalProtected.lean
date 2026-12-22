import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.CheckedRefinement
import Kernel.Proofs.RunSecurityDma

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Refinement
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.PinnedKernel

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem Replays.protectedStep {w : InitialWorld} {e : PlatformEnv}
    {sig : SignalSchedule} {b : PlatformState} {k : Nat}
    (p : Replays) (hb : Booted Kernel.Proofs.selectedKernel w e b)
    (cov : CoveredPrefix e sig b (k+1))
    (src : Checked.Transport.protectedStep e (Checked.Execution.steppedWith e sig b k)) :
    Transport.protectedStep e (steppedWith e sig b k) := by
  have matchRun : Match e sig b := p.matchRun hb
  have next := matchRun.covered.mp cov
  rw [matchRun.stepped (cov.mono (Nat.le_succ k))]
  dsimp only [Transport.protectedStep]
  rw [p.step_eq hb next]
  refine ⟨src.1,src.2.1,?_⟩
  intro m back same
  obtain ⟨agree,a,c,ha,hc,eq⟩ := src.2.2 m back same
  have nic : AgreeOn (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) c a :=
    fun q hq => (eq q (Direct.RunSecurity.nic_outside_slot hb.1 hq 0)).symm
  let x := Checked.Execution.steppedWith e sig b k
  let y := { x with cpu := { x.cpu with external := m } }
  have right : Platform.step e y = Checked.Platform.step e y :=
    Direct.DmaRun.Replay.step_eq (x := y) (p hb next ha nic) hc
  rw [right]
  exact agree

end Kernel.Proofs.Refinement
