import Kernel.Proofs.ChildRowStep
import Kernel.Proofs.ChildVectorWrite

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildVector
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open SlotModel.VectorIO
open SlotModel.DwordCompare
set_option autoImplicit false
set_option maxRecDepth 8192

def Checked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (u : Nat) (a : PlatformState) : Check := fun t y c o =>
  ChildRow.LocalRowEdge w e sig u a t y c o ∧
    ∀ j z, Original i z a → WriteSource i j z u a t y c o

end Kernel.Proofs.Direct.ChildVector
