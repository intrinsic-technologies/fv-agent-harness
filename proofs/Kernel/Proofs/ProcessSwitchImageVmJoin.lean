import Kernel.Proofs.ProcessSwitchImageVmFront
import Kernel.Proofs.ProcessSwitchImageVmMemory
import Kernel.Proofs.ProcessSwitchImageVmBound

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.VmImage
set_option autoImplicit false
set_option maxRecDepth 8192

theorem rowsOfTail (h : Tail) : Rows (fun n => (18 ≤ n ∧ n ≤ 21) ∨ n = 23) := by
  intro w e sig b j i n ip entry call nr
  rcases nr with range | accepted
  · by_cases isArch : Kernel.Spec.Guarantees.ProcessView.nr
        (Kernel.Proofs.Checked.Execution.traceWith e sig b) j = 21
    · exact arch entry call isArch
    exact SlotModel.UserAlloc.Vm.Peer.memory entry call ⟨range.1,by omega⟩
  exact execOfTail h entry call accepted

theorem imagesOfTail (h : Tail) : VmImages := by
  intro w e sig b j v n ip d i entry call nr ne lt cov user live
  exact Rows.images (accepts := fun n => (18 ≤ n ∧ n ≤ 21) ∨ n = 23)
    (@rowsOfTail _ h) entry call nr ne lt cov user live

theorem otherOfTail (h : Tail) : PipeRetry.VmOther := by
  intro w e sig b j v n ip d entry call nr lt interior bound
  exact Rows.other (accepts := fun n => (18 ≤ n ∧ n ≤ 21) ∨ n = 23)
    (@rowsOfTail _ h) entry call nr lt interior bound

end Kernel.Proofs.Direct.ProcessSwitch.VmImage
