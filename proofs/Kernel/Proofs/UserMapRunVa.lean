import Kernel.Proofs.UserMapRunLow
import Kernel.Proofs.UserMapRunHuge

namespace Kernel.Proofs.Direct.UserMap
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {s : Fin 16} {va sp ret : Addr} {x : View}

theorem translate_leaf (h : TranslateCaller s va sp ret x) :
    Cert (translateCost x.ram s va) x (Translated s va sp ret x) := by
  by_cases small : Small va
  · exact translate_small h small
  · rw [translateCost,ite_eq_right small]
    exact (lookup_select h).bind fun _ a => translate_large_tail h a small

end Kernel.Proofs.Direct.UserMap
