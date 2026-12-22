import Kernel.Proofs.UserFaultLeafFinal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.FaultDispatch.PrepCleanup (RichStep followRichMx)
open SlotModel.Schedule (Restored Popped flagsRam TrapFrame)
open KeyHandoff (IretTick IretTickStrong iretStrongPlan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b0 f : PlatformState} {l : Nat} {v : Fin 16} {fs ret entry sp : Addr}

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b0 f : PlatformState} {l : Nat} {v : Fin 16} {fs ret entry sp : Addr}

def FreshPhys (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => FaultRichTick w e sig k a c o ∨
    KeyHandoff.IretPhys w e sig k a c o

end Kernel.Proofs.Direct.RunGuardCold
