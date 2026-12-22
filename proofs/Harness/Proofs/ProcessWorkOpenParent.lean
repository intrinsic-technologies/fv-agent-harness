import Harness.Proofs.ProcessWorkOpenCloseSpec
import Harness.Proofs.ProcessToolsParent
import Harness.Proofs.ProcessToolsVisits
import Kernel.Proofs.ProcessSwitchBoundary
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

namespace Harness.Proofs.ProcessWorkspace
open JobChannel.HTTPS.Agent Harness.Spec.Runtime
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct (pin pin_eq_pinned)
variable {r : KernelRun} {k n : Nat}

theorem scratchCalls (kernel : Kernel) (cov : r.Covered (k+n)) (first : FirstUser r.state k)
    (parent : ProcessTools.ParentClasses r k n) (closed : ScratchClose r k n) :
    ScratchCalls r k n := by
  intro j lo hi issue alloc earlier h low lt call
  have upper := Nat.lt_trans lt hi
  have prior := parent h low upper call
  have noExit : nr r.state h ≠ 25 := by
    intro code
    have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
    have enter : Call pin r.state 1 h := by rw [pin_eq_pinned]; exact call
    have ended := Kernel.Proofs.Direct.ProcessSwitch.exit boot first cov 1 h low upper enter code
    have atJ : User r.state j 1 := ⟨issue.1,issue.2.1⟩
    have atH : User r.state h 1 := ⟨call.1,call.2.1⟩
    exact ended j lt (Nat.le_of_lt hi) atJ
      ((ProcessTools.tools_pid kernel (cov.mono (Nat.le_of_lt hi)) atJ).trans
       (ProcessTools.tools_pid kernel (cov.mono (Nat.le_of_lt upper)) atH).symm)
  refine ⟨?_,closed j lo hi issue alloc earlier h low lt call,?_⟩
  · have safe := prior.noRebinding
    simp only [List.mem_cons,List.not_mem_nil,or_false] at safe ⊢
    omega
  intro pipe
  cases prior with
  | pipe _ _ flags => rw [flags]; rfl
  | fork code _ _ _ _ => omega
  | ordinary allowed _ =>
    rw [pipe] at allowed
    exact absurd allowed (by decide)

end Harness.Proofs.ProcessWorkspace
