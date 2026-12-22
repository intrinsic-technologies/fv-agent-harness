import Kernel.Proofs.ProcessRunPendingKept

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Denial
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.Schedule (stateWord)
set_option autoImplicit false

def LiveKept (i : Fin 16) (m n : Ram) : Prop :=
  ∀ v : Fin 16, v ≠ i → stateWord m v = 1 → Pending v m → stateWord n v = 1 ∧ Pending v n

end Kernel.Proofs.Direct.SlotModel.NetRun.Denial
