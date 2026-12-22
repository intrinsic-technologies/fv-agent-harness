import Kernel.Proofs.ScheduleRunRetryRoot
import Kernel.Proofs.ScheduleRunRoundChoose
import Kernel.Proofs.ScheduleRunRoundDrive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum Retry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l : Nat}
    {a b c : PlatformState} {idle flag : Bool} {first n : Nat} {ret : Addr}

structure RetryStart (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (idle : Bool) (first n : Nat) (ret : Addr) (flag : Bool)
    (l : Nat) (b c : PlatformState) : Prop where
  ready : Ready w e c
  kernel : KernelState c
  cursor : RetryFrame idle first n ret (view c)
  call : Retry (roundSlot first n) (retrySp idle) (view c)
  bit : c.cpu.GPR[15].setWidth 8 = setccSpec flag
  cr3 : c.cpu.CR3 = if flag then root (some 0) else b.cpu.CR3
  frame : Frame (RetryOutside idle) b.cpu.external c.cpu.external
  system : UserState.System b.cpu → UserState.System c.cpu
  data : DataKept b c
  prior : UserRun.Prior sig l c

end Kernel.Proofs.Direct.SlotModel.Schedule
