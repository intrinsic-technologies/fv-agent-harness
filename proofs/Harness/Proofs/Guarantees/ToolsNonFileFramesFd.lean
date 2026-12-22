import Harness.Proofs.Guarantees.ToolsNonFileFramesDescriptor
import Harness.Proofs.Guarantees.ToolsNonFileFramesWrite
import Harness.Proofs.ProcessWorkspaceInputs
import Harness.Proofs.Guarantees.ClosureLaunch

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.StartView
open JobChannel.HTTPS.Agent Harness.Spec.Runtime
open Kernel.Spec.Guarantees Kernel.Proofs.Direct

theorem writeCloseDupFrames :
    AfterStart fun r k n =>
      ∀ i j l, k ≤ j → l ≤ k+n → ProcessView.Next r.state i j l →
        ProcessView.Call large r.state i j → ProcessView.nr r.state j ∈ [1,5,28] →
        ProcessView.Frame i (r.state j) (r.state l) (ProcessView.output (r.state j) i) := by
  intro r _ _ k n _ cov i j l _ hi next call number
  have boot : Booted pin r.world r.env r.initial := by
    rw [pin_eq_pinned]
    exact r.boot
  have issued : ProcessView.Call pin r.state i j := by
    rw [pin_eq_pinned]
    exact call
  have cuts : ProcessSwitch.ImageCuts := Harness.Proofs.Headline.closeLaunchAtBoot.1
  have kept : ProcessView.Unchanged i (r.state j) (r.state l) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at number
    rcases number with write | fd
    · exact Pipeout.writeAtNext cuts boot (cov.mono hi) next issued write
    exact closeDupAtNext cuts boot (cov.mono hi) next issued fd
  exact ⟨kept.tables,kept.mappings,fun p hp _ => kept.bytes p hp id⟩

end Harness.Proofs.ProcessWorkspace.StartView
