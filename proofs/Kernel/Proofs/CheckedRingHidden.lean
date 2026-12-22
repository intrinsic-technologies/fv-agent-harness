import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.CheckedRefinement
import Kernel.Proofs.Checked.Memory
import Kernel.Spec.Guarantees.Security

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Refinement
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.PinnedKernel
open Kernel.Proofs.Direct.DmaRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem Replays.ringHidden (p : Replays)
    (ref : Checked.Ring3HiddenReadConfined Kernel.Proofs.selectedKernel) :
    Ring3HiddenReadConfined Kernel.Proofs.selectedKernel := by
  intro w e sig b hb k i other cov
  have h := p.matchRun (sig := sig) hb
  dsimp only
  rw [h.stepped cov]
  intro user active backing outside
  obtain ⟨gap,read⟩ := ref w e sig b hb k i other (h.covered.mp cov) user active backing outside
  refine ⟨gap,?_⟩
  intro next
  have hc := h.covered.mp next
  obtain ⟨same,tables,m,n,ret,ret',agree⟩ := read hc
  let x := Checked.Execution.steppedWith e sig b k
  let y := { x with cpu := { x.cpu with external := other } }
  have varied : Platform.step e y = Checked.Platform.step e y :=
    Replay.step_eq (x := y) (p hb hc ret agree) ret'
  dsimp only [y,x] at varied
  rw [p.step_eq hb hc, varied]
  exact ⟨same,tables⟩

end Kernel.Proofs.Refinement
