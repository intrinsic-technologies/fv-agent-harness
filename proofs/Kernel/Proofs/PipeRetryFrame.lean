import Kernel.Proofs.PipeRetry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold ProcessPipeCall ProcessSwitch
open SlotModel.SysTransition (readParkFrames writeParkFrames)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

theorem scalarRetryPlan : ScalarRetryPlan := by
  intro w e sig b u ret idle first n flag k x t a h nr
  rcases nr with rd | wr
  · obtain ⟨m,pos,plan⟩ := readParkFrames h rd
    rw [rd]
    exact ⟨m,pos,(plan.map fun _ _ _ _ _ step => step.2.1).weaken fun out =>
      ⟨out.1,out.2.2.2.1⟩⟩
  obtain ⟨m,pos,plan⟩ := writeParkFrames h wr
  rw [wr]
  exact ⟨m,pos,(plan.map fun _ _ _ _ _ step => step.2.1).weaken fun out =>
    ⟨out.1,out.2.2.2.1⟩⟩

end Kernel.Proofs.Direct.PipeRetry
