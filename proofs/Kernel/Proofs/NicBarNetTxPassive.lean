import Kernel.Proofs.NicBarNetTxTick
import Kernel.Proofs.AssemblyPassiveTx
import Kernel.Proofs.AssemblyStrongTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x : PlatformState}
  {Q : Check} {n i j : Nat} {R : Resume.Post}

def PassiveTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop :=
  RunService.GuardedCpu w e sig k a c o ∧ Assembly.Slice.StrongTick w e sig b k a c o ∧
    a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc ∧
    (∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig k) a) → ¬ TxMiss p) ∧
    Frame SysTransition.GuardBytes a.cpu.external c.cpu.external ∧
    c.cpu.CR3 = a.cpu.CR3 ∧ c.cpu.CPL = 0

end Kernel.Proofs.Direct.SlotModel.NetRow
