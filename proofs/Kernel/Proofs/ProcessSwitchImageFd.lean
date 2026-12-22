import Kernel.Proofs.ProcessSwitchImage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
set_option autoImplicit false

def FdCalls (n : Nat) : Prop := (5 ≤ n ∧ n ≤ 7) ∨ (27 ≤ n ∧ n ≤ 29)

def FdImages : Prop := ImageCalls FdCalls

end Kernel.Proofs.Direct.ProcessSwitch
