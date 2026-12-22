import Harness.Proofs.ProcessWorkOpenSlots
import Harness.Proofs.ProcessWorkOpenBody
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Harness.Proofs.ProcessWorkspace
open JobChannel.HTTPS.Agent Harness.Spec.Runtime
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct Kernel.Proofs.Direct.ProcessFiles

variable {r : KernelRun} {k n stop : Nat}

private theorem openCell {j t : Nat} (hb : Booted pin r.world r.env r.initial)
    (cov : r.Covered t) (call : ProcessView.Call pin r.state 1 j)
    (nr : (r.state j).cpu.GPR[0] = 4)
    (app : ProcessView.Files.Applied r.state j t) (d : Fin 32)
    (other : (r.state t).cpu.GPR[0].toNat ≠ d.val) :
    Frame (OpenSupport.Cell d) (r.state j).cpu.external (r.state t).cpu.external := by
  have sim : Kernel.Proofs.Refinement.Match r.env r.signals r.initial := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have seen := app.pc
  have num : (r.state j).cpu.GPR[0].toNat = 4 := by rw [nr]; rfl
  unfold Harness.Spec.Runtime.Run.state at num seen other ⊢
  rw [pre] at num
  rw [sim.state cov] at seen other
  rw [pre,sim.state cov]
  by_cases cap : ProcessRun.field (Kernel.Proofs.Checked.Execution.traceWith r.env r.signals
      r.initial j) 1 ProcessRun.lm.procFsCapOff = 0
  · have checked : CheckedNumber (Kernel.Proofs.Checked.Execution.traceWith r.env r.signals
        r.initial j).cpu.GPR[0].toNat := by rw [num]; unfold CheckedNumber; decide
    obtain ⟨m,le,applied,ans⟩ := denialResult issued checked
      cap app.order (.inr seen)
    have same := ProcessFiles.unique (physicalApplied sim (cov.mono le) applied) app
    subst m
    exact OpenSupport.denied ans
  obtain ⟨m,le,applied,ans⟩ := openResult ent issued num cap app.order (.inr seen)
  have same := ProcessFiles.unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  exact OpenSupport.opened ans other

theorem openFrame (cov : r.Covered stop) : OpenFrame r stop := by
  intro j t le call nr app d other
  have hb : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have issued : ProcessView.Call pin r.state 1 j := by rw [pin_eq_pinned]; exact call
  exact OpenSupport.cell (openCell hb (cov.mono le) issued nr app d other)

end Harness.Proofs.ProcessWorkspace
