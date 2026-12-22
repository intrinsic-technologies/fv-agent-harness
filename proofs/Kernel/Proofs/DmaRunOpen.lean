import Kernel.Proofs.ServiceOpen

namespace Kernel.Proofs.Direct.DmaRun
open Kernel.Spec
set_option autoImplicit false

def AdminOpen (d : Ena.Device) : Prop :=
  d.ctrl.adminTail ≠ none → d.ctrl.wedged = false

end Kernel.Proofs.Direct.DmaRun
