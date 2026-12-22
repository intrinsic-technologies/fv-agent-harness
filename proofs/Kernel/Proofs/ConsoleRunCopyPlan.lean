import Kernel.Proofs.ConsoleRunChanged
import Kernel.Proofs.ConsoleRunCarry
import Kernel.Proofs.EntryRestoreHandoffEnter

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Payload
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Elf EntryRestore EntryRestore.Rep
open Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i n : Nat} {R : Resume.Post}

def CopyCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => NicExec.Guarded w e sig k a c o ∨ PageStore.Checked w e sig k a c o

theorem fromRead (path : Resume.PlanCost e sig (PC.protect (NicExec.Guarded w e sig)) n i b R) :
    Resume.PlanCost e sig (PC.protect (CopyCheck w e sig)) n i b R :=
  path.map fun _ _ _ _ _ h => ⟨.inl h.1,h.2⟩

theorem fromStore (path : Resume.PlanCost e sig (PC.protect (PageStore.Checked w e sig)) n i b R) :
    Resume.PlanCost e sig (PC.protect (CopyCheck w e sig)) n i b R :=
  path.map fun _ _ _ _ _ h => ⟨.inr h.1,h.2⟩

end Kernel.Proofs.Direct.Console.Payload
