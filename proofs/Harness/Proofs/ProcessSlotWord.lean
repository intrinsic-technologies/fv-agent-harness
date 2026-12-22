import Harness.Proofs.ProcessSlotWordSpec
import Harness.Proofs.ProcessSlotStoreMov
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86Proofs
open Kernel.Spec
open Kernel.Proofs.Direct (pin pin_eq_pinned)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual

theorem movLoadTransport : MovLoadTransport := by
  intro guest w e sig b j p home live hb
  dsimp only
  intro s t bytes known next cov user step event _ clear root mapped ready agree form code gstep _
  obtain ⟨rex,reg,am,hr,hv,hx,hb',rfl,pre,le⟩ := form
  have boot : Kernel.Spec.Guarantees.Booted pin w e b := by rw [pin_eq_pinned]; exact hb
  have out := loadStep (guest := guest) (home := home) (live := live)
    (homeP := Window.home (Window.large.1 p)) (w := w) (e := e) (sig := sig)
    (b := b) (j := j) (p := p) (s := s) (t := t) (known := known)
    (fun v _ => slotBase_eq p v) rex hr reg am hv hx hb' boot cov user step event clear root
    mapped ready agree code pre gstep
  obtain ⟨ring,clear',root',mapped',post⟩ := out
  refine ⟨ring,clear',root',mapped',post.mono ?_⟩
  intro i hi
  unfold after
  split <;> exact le i hi

theorem movStoreTransport : MovStoreTransport := by
  intro guest w e sig b j p home live hb
  dsimp only
  intro s t bytes known next cov user step event _ clear root mapped ready agree form code gstep _
  obtain ⟨rex,reg,am,hr,hv,hx,hb',rfl,pre,le⟩ := form
  have boot : Kernel.Spec.Guarantees.Booted pin w e b := by rw [pin_eq_pinned]; exact hb
  obtain ⟨ring,clear',root',mapped',post⟩ :=
    movStoreStep (guest := guest) (home := home) (live := live) (w := w) (e := e)
      (sig := sig) (b := b) (j := j) (p := p) (s := s) (t := t) (known := known)
      rex hr reg am hv hx hb' boot cov user step event clear root mapped ready agree code pre gstep
  exact ⟨ring,clear',root',mapped',post.mono le⟩

end Harness.Proofs.ProcessSlotTransport
