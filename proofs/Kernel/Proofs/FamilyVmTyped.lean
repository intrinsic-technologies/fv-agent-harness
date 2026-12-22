import Kernel.Proofs.FamilyVmAnswer
import Kernel.Proofs.AssemblyRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall AnswerWords GuardBytes)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick LaterUser UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {j n : Nat} {i : Fin 16} {ip : Addr}

def MunmapTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) : Check :=
  fun k a c o => EntryStep w e sig k a c o ∨ VmLog w e sig b k a c o

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
