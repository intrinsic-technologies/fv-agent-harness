import Kernel.Proofs.RunServiceReplayed
import Kernel.Proofs.NicBarSlotPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def Paused (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun i a z o => RunService.Replayed w e sig i a z o ∧ a.cpu.CPL = 0

structure Bell (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (next : Addr) (off : Nat) (src : BitVec 3)
    (k : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  result : NicBar.SlotResult w e sig next off src k x j y
  last : ∃ l z o, j = l+1 ∧ Span e sig (Paused w e sig) k x l z ∧
    Matches (view x) (view z) ∧ Edge e sig l z y o ∧
    NicBar.SlotRetirement w e sig next off src l z y o

end Kernel.Proofs.Direct.DmaRun
