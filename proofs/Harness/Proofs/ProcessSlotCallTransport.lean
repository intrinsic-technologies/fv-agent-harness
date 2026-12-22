import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open Kernel.Proofs.Direct (pin pin_eq_pinned)

theorem callTransportOfSteps (direct : CallRelStep) (indirect : CallIndirectStep) :
    SlotTransportFor callForm := by
  intro guest w e sig b j p home live hb
  dsimp only
  intro s t bytes known next cov user step event _ clear root mapped ready agree form code gstep _
  have boot : Kernel.Spec.Guarantees.Booted pin w e b := by rw [pin_eq_pinned]; exact hb
  obtain ⟨rfl,kind⟩ := form
  rcases kind with ⟨disp,rfl,low,pre⟩ | other
  · exact direct (guest := guest) (sig := sig) (j := j) (p := p) (s := s) (t := t)
      disp boot cov user step event clear root mapped ready agree code low pre gstep
  · exact indirect (guest := guest) (sig := sig) (j := j) (p := p) (s := s) (t := t)
      boot cov user step event clear root mapped ready agree code other gstep

end Harness.Proofs.ProcessSlotTransport
