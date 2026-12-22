import Kernel.Proofs.UserMapRunReload
import Kernel.Proofs.UserMapRunFlush
import Kernel.Proofs.UserMapRunReloadPlan
import Kernel.Proofs.AssemblySliceCostReload
import Kernel.Proofs.AssemblySliceCostInvalid
import Kernel.Proofs.RegistryPCJournalPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
open Kernel.Proofs.Direct.UserMap (current ReloadEvent ReloadChecked reload_issue reload_installed)
open Kernel.Proofs.Direct.UserMap.CheckedUnmap (Step)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i k : Nat}
  {model a b c : PlatformState} {o : StepObs} {x : View} {s : Fin 16} {n m : Nat}
  {P Q : View → Prop} {st ret : Addr}

theorem Step.ofControlled (h : ControlledKernel w e sig k a c o) : Step w e sig model k a c o :=
  ⟨.kernel h.1,h.checked model⟩

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
