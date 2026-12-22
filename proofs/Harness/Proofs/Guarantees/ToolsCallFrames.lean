import Harness.Proofs.ProcessToolsView
import Harness.Proofs.Guarantees.ToolsNonFileFramesPoll
import Harness.Proofs.Guarantees.ToolsStatFrame
import Harness.Proofs.Guarantees.ToolsNonFileFramesFd
import Harness.Proofs.Guarantees.ToolsNonFileFramesWait
import Harness.Proofs.Guarantees.ToolsNonFileFramesPipeCreation
import Harness.Proofs.Guarantees.ToolsExecFrames

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.StartView
open Harness.Spec.Runtime JobChannel.HTTPS.Agent Kernel.Spec.Guarantees

private theorem groups : ProcessTools.nonReadCalls.all (fun n => decide
    (n ∈ [1,5,28] ∨ n ∈ [4,8,10,11,12,15,22] ∨ n = 24 ∨ n = 27 ∨ n = 30)) = true := by
  decide

private theorem fileNumbers : [4,8,10,11,12,15,22].all (fun n => decide
    (n ∈ [4,8,10,11,12,14,15,22,23])) = true := by
  decide

private theorem nonFile {r : KernelRun} {i : Fin 16} {j : Nat}
    (h : ProcessView.nr r.state j = 24 ∨ ProcessView.nr r.state j = 27 ∨
      ProcessView.nr r.state j = 30) : ¬ ProcessView.Files.Number (r.state j) i := by
  rintro (a | ⟨a,_⟩) <;> unfold ProcessView.nr at h <;>
    rcases h with h | h | h <;> rw [h] at a <;> exact absurd a (by decide)

theorem toolsCallFrames : AfterStart (fun r k n =>
  ∀ i j l, k ≤ j → l ≤ k+n → ProcessView.Next r.state i j l →
    ProcessView.Call large r.state i j → ProcessView.Registers r.state j l →
    (ProcessView.nr r.state j ∈ ProcessTools.nonReadCalls ∨
      (ProcessView.nr r.state j = 23 ∧ (r.state l).cpu.GPR[0] ≠ 0)) →
    ProcessView.Frame i (r.state j) (r.state l) (ProcessView.output (r.state j) i)) := by
  intro r ed run k n first cov i j l lo hi next call regs kind
  rcases kind with ordinary | ⟨exec,failed⟩
  · rcases of_decide_eq_true (List.all_eq_true.mp groups _ ordinary) with fd | file | other
    · exact writeCloseDupFrames r ed run k n first cov i j l lo hi next call fd
    · have hit : ProcessView.Files.Number (r.state j) i :=
        .inl (of_decide_eq_true (List.all_eq_true.mp fileNumbers _ file))
      exact toolsFileFramesOfStat toolsStatFrame r ed run k n first cov i j l lo hi next call regs hit file
    · have away := nonFile (i := i) other
      rcases other with wait | pipe | scan
      · exact nonFileWaitFrame r ed run k n first cov i j l lo hi next call regs away wait
      · exact nonFilePipeCreationFrame r ed run k n first cov i j l lo hi next call regs away pipe
      · exact nonFilePollFrame r ed run k n first cov i j l lo hi next call regs away scan
  · exact ToolsExecFrames r ed run k n first cov i j l lo hi next call regs exec failed

end Harness.Proofs.ProcessWorkspace.StartView
