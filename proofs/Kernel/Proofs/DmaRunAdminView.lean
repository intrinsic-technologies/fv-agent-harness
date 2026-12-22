import Kernel.Proofs.ServiceOpen

namespace Kernel.Proofs.Direct.DmaRun
open Kernel.Spec
set_option autoImplicit false

def adminView (d : Ena.Device) : Ena.Device :=
  { resetting := d.resetting, resetFinished := d.resetFinished, adminHead := d.adminHead
    ctrl := { disabled := d.ctrl.disabled, failed := d.ctrl.failed, adminTail := d.ctrl.adminTail
              txSqDestroyed := d.ctrl.txSqDestroyed, txCqDestroyed := d.ctrl.txCqDestroyed } }

end Kernel.Proofs.Direct.DmaRun
