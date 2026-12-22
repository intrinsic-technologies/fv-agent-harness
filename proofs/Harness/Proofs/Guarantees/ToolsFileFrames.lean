import Harness.Proofs.Guarantees.ToolsFileFramesList

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.StartView
open JobChannel.HTTPS.Agent Harness.Spec.Runtime
open Kernel.Spec.Guarantees

theorem toolsFileFramesOfStat
    (stat : AfterStart (fun r k n => ∀ i j l, k ≤ j → l ≤ k+n →
      ProcessView.Next r.state i j l → ProcessView.Call large r.state i j →
      ProcessView.Registers r.state j l → ProcessView.Files.Number (r.state j) i →
      ProcessView.nr r.state j = 8 →
      ProcessView.Frame i (r.state j) (r.state l) (ProcessView.output (r.state j) i))) :
    AfterStart (fun r k n => ∀ i j l, k ≤ j → l ≤ k+n →
      ProcessView.Next r.state i j l → ProcessView.Call large r.state i j →
      ProcessView.Registers r.state j l → ProcessView.Files.Number (r.state j) i →
      ProcessView.nr r.state j ∈ [4,8,10,11,12,15,22] →
      ProcessView.Frame i (r.state j) (r.state l) (ProcessView.output (r.state j) i)) := by
  intro r ed run k n first cov i j l lo hi next call regs number nums
  by_cases statNum : ProcessView.nr r.state j = 8
  · exact stat r ed run k n first cov i j l lo hi next call regs number statNum
  by_cases listNum : ProcessView.nr r.state j = 11
  · exact toolsListFrame r ed run k n first cov i j l lo hi next call regs number listNum
  have quiet : ProcessView.nr r.state j ∈ [4,10,12,15,22] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,statNum,listNum,false_or] at nums ⊢
    exact nums
  exact ToolsPaths.pathFrame quiet r ed run k n first cov i j l lo hi next call regs number rfl

end Harness.Proofs.ProcessWorkspace.StartView
