import Kernel.Proofs.ScheduleRunRetryDecision
import Kernel.Proofs.SysTransitionRetryControl
import Kernel.Proofs.SysTransitionRetryReturnSites

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (scanTop retrySp RetryFrame roundSlot)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Retry RetryControl AtRetryHandler RetrySaves
  RetryStack RetryReturned RestoreRoot procWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {base x : PlatformState} {idle flag : Bool} {first n : Nat} {ret sp : Addr}
  {u : Option (Fin 16)}

structure RetryReturn (w : InitialWorld) (e : PlatformEnv) (sp : Addr) (a b : PlatformState) :
    Prop where
  ready : Ready w e b
  back : UserRun.TrapBacked b.cpu.external
  segments : Trap.Segments b
  kept : Kept a b
  data : DataKept a b
  caches : Trap.Caches a b
  pc : b.cpu.RIP = 0x20858a
  rsp : (view b).regs[4] = sp + 8
  saves : RetrySaves (view a) (view b)
  stack : Frame (RetryStack sp) a.cpu.external b.cpu.external
  restore : ∀ u, RestoreRoot a.cpu.external u → RestoreRoot b.cpu.external u

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
