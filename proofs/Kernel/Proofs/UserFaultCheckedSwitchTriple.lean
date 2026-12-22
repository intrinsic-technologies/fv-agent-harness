import Kernel.Proofs.UserFaultCheckedSwitchDispatch
import Kernel.Proofs.ScheduleRunRetryDecision
import Kernel.Proofs.SysTransitionRetryReturnSites
import Kernel.Proofs.UserFaultCheckedSwitch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule (root Installed TrapSwitchCheck TrapSwitchReturn)
open Kernel.Proofs.Direct.SlotModel.Schedule (scanTop retrySp RetryFrame RetryOutside)
open Kernel.Proofs.Direct.SlotModel.SysTransition (RestoreRoot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {base b : PlatformState} {idle flag : Bool} {first n : Nat} {ret : Addr} {u : Option (Fin 16)}

theorem checkedTrapSwitchAt {i : Option (Fin 16)}
    (he : EnvValid c6iMetalLayout e) (ready : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (pc : b.cpu.RIP = 0x2074ec) (src : b.cpu.GPR[7] = root i)
    (target : Installed b.cpu.external i)
    (stack : Inside Inputs b.cpu.GPR[4] 8)
    (word : memLoad b.cpu.external b.cpu.GPR[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (Assembly.Slice.CheckedTick w e sig base) 2 k b
      (fun l c => Span e sig (TrapSwitchCheck w e sig i) k b l c ∧
        k+2 ≤ l ∧ TrapSwitchReturn w e i b ret c) := by
  have plan := Schedule.controlledSwitch (k := k) (Trap.handler (sig := sig) he) ready back seg
    pc src target stack word low
  apply (plan.history.map (Q := Assembly.Slice.CheckedTick w e sig base)
    fun _ _ _ _ _ hit => rootStepChecked hit).weaken
  rintro l c ⟨path,lo,out⟩
  exact ⟨path.map fun _ _ _ _ _ hit => hit.1,lo,out⟩

structure RetryRestoredAt (w : InitialWorld) (e : PlatformEnv) (idle : Bool) (first n : Nat)
    (ret : Addr) (flag : Bool) (u : Option (Fin 16)) (b c : PlatformState) : Prop where
  ready : Ready w e c
  back : UserRun.TrapBacked c.cpu.external
  segments : Trap.Segments c
  data : DataKept b c
  caches : Trap.Caches b c
  system : UserState.System b.cpu → UserState.System c.cpu
  kept : flag = false → Kept b c
  cursor : RetryFrame idle first n ret (view c)
  pc : c.cpu.RIP = 0x2085c2
  sp : c.cpu.GPR[4] = scanTop idle
  result : c.cpu.GPR[0] = b.cpu.GPR[0]
  cr3 : c.cpu.CR3 = if flag then root u else b.cpu.CR3
  frame : Frame (RetryOutside idle) b.cpu.external c.cpu.external

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
