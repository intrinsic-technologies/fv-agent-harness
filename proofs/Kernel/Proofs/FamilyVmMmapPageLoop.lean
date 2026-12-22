import Kernel.Proofs.FamilyVmMmapPageSearchJournal
import Kernel.Proofs.UserImageRunMappedTail

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserAlloc (cursor4K cursor4K_nat)
open Kernel.Proofs.Direct.SlotModel.UserImage (MappedCall MappedPost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {u : View} {k : Nat} {b : PlatformState}

def IterOut (u : View) (q c : Nat) (z : View) : Prop :=
  (∃ c', (c' = c+1 ∨ c' = 0) ∧ PageHead u (q+1) c' z) ∨
    (bump ((c+1) * 4096) = Direct.UserAlloc.pageUp u.regs[2] ∧ PageFound u (q+1) z)

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
