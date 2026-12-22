import Kernel.Proofs.AssemblyPark
import Kernel.Spec.Guarantees.ProcessView.Calls

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView
open RunGuardCold
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false

def Issued (s : TraceStates) (k j : Nat) (i : Slot) (write : Bool) : Check :=
  fun t _ _ _ => ∀ p wr data, Commit s k t p wr data →
    wr = write ∧ Issuer pin s k t p wr data i j

end Kernel.Proofs.Direct.ProcessPipeVector
