import Kernel.Proofs.DmaRunPolling

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m : Ram} {h l : Nat} {w : InitialWorld} {e : PlatformEnv}
  {sig : SignalSchedule} {x y : PlatformState} {k j : Nat} {o : StepObs}

theorem Polling.later_edge (p : Polling h x) (mark : Marker l x.cpu.external)
    (lt : h < l) (bound : l < 32) (edge : Edge e sig k x y o)
    (chk : AcqCheck e sig k x y o) : Marker l y.cpu.external := by
  obtain ⟨_,ret,_⟩ := chk.2
  have now := mark.frame ((chk.cpu ret).1.mono acq_dma)
  have step := (p.ready.step p.dma edge chk ret).1
  rcases p.poll with ⟨head,_,_⟩ | ⟨_,hdr⟩
  · exact now.later step (by rw [head]; exact lt) bound p.ready.single
  · exact now.frame (step.idle hdr.tail).2

theorem Polling.later (p : Polling h x) (mark : Marker l x.cpu.external)
    (lt : h < l) (bound : l < 32) (path : Span e sig (AcqCheck e sig) k x j y) :
    Polling h y ∧ Marker l y.cpu.external := by
  apply path.fold (fun _ a => Polling h a ∧ Marker l a.cpu.external) ⟨p,mark⟩
  rintro _ _ _ _ ⟨prev,clear⟩ edge chk
  exact ⟨prev.edge edge chk,prev.later_edge clear lt bound edge chk⟩

end Kernel.Proofs.Direct.DmaRun
