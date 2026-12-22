import Harness.Proofs.ProcessFilePoolSpec
import Kernel.Proofs.ProcessFilePoolSpec
import Harness.Proofs.ProcessPinned

namespace Harness.Proofs.ProcessToolFiles

open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem openHistoryAtCuts (physical : ProcessFilePool.OpenAtCuts) : OpenHistoryAtCuts := by
  intro r k n _first covered h t j _lower before bound call number app ok user same keep
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have issued : Call pin r.state 1 h := by rw [pin_eq_pinned]; exact call
  have retained : ProcessFilePool.Retained r.state t j := by
    intro m lo hi entry
    rw [pin_eq_pinned] at entry
    exact keep m lo hi entry
  exact physical boot (covered.mono bound) before issued number app ok user same retained

end Harness.Proofs.ProcessToolFiles
