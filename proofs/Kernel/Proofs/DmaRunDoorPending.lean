import Kernel.Proofs.DmaRunTeardownWire

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false

variable {cfg : Ena.Config} {m : Ram} {d z : Ena.Device}

def TeardownPending (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop :=
  ∀ tail, s.nic.ctrl.adminTail = some tail →
    TeardownAt (withCtrl s {s.nic.ctrl with adminTail := none}) tail

end Kernel.Proofs.Direct.DmaRun
