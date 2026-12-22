import Kernel.Proofs.RunNmiInterval
import Kernel.Proofs.RunCold
import Kernel.Proofs.EntryRestoreRepScheduled
import Kernel.Proofs.ScheduleRunSwitchCall
import Kernel.Proofs.ScheduleRunExitSwitch
import Kernel.Proofs.SlotModelHandlers
import Kernel.Proofs.UserRunAvailable
import Kernel.Proofs.RegistryLaunchPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {start a b c : PlatformState} {i k : Nat} {o : StepObs} {I : Invariant}

structure SwitchInput (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (dst : Option (Fin 16)) (ret : Addr) : Prop where
  ready : SlotModel.Ready w e a
  pc : a.cpu.RIP = 0x2074ec
  src : a.cpu.GPR[7] = Schedule.root dst
  target : Schedule.Installed a.cpu.external dst
  stack : Inside Inputs a.cpu.GPR[4] 8
  word : memLoad a.cpu.external a.cpu.GPR[4] 64 = ret
  low : ret.toNat < 2^30

structure LaunchInput (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (start : PlatformState) (online : Bool) (i : Nat) (a : PlatformState)
    (ip sp : Addr) : Prop where
  scheduled : Registry.Scheduled w e sig start online i a
  pc : a.cpu.RIP = 0x201fc1
  r12 : a.cpu.GPR[12] = SlotModel.Schedule.stride 0
  tf : a.cpu.GPR[3] = Schedule.stackTF
  rsp : a.cpu.GPR[4] = 0x123ff20
  rd : memLoad a.cpu.external 0x123ff48 64 = 0x2071e4
  ctx : RoleLoader.Context a.cpu.external 0 ip sp
  ipLow : ip.toNat < 2^47
  spLow : sp.toNat < 2^47
  root : a.cpu.CR3 = c6iMetalLayout.slotPml4 0
  cur : memLoad a.cpu.external 0x20d1f0 32 = 0

inductive Cut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (start : PlatformState) (k : Nat) (b : PlatformState) : Prop
  | paging : (∀ j ≤ k, ¬ RunCold.Exit w e sig start j) → Cut w e sig start k b
  | wipe {i : Nat} {a : PlatformState} {j : EntryRestore.Rep.Wipe} :
      Live.Ready w e a → EntryRestore.Rep.Wipe.Cursor j 0 a →
      During e sig start i a j.count (EntryRestore.Rep.Wipe.Post w e sig j i a) k →
      Cut w e sig start k b
  | switchRoot {i : Nat} {a : PlatformState} {dst : Option (Fin 16)} {ret : Addr} :
      SwitchInput w e a dst ret → SlotModel.KernelState a →
      During e sig start i a 2 (fun _ => Schedule.SwitchReturn w e dst a ret) k →
      Cut w e sig start k b
  | trapRoot {i : Nat} {a : PlatformState} {dst : Option (Fin 16)} {ret : Addr} :
      SwitchInput w e a dst ret → UserRun.TrapBacked a.cpu.external → SlotModel.Trap.Segments a →
      During e sig start i a 2 (fun _ => Schedule.TrapSwitchReturn w e dst a ret) k →
      Cut w e sig start k b
  | launch {i : Nat} {a : PlatformState} {online : Bool} {ip sp : Addr} :
      LaunchInput w e sig start online i a ip sp → i ≤ k →
      Console.PreUser (traceWith e sig start) (k+1) → Cut w e sig start k b
  | kernel {n : Bool} : SlotModel.Ready w e b → KernelEntry n b →
      Resume.Eligible sig k b → Cut w e sig start k b
  | userNmi {slot : Fin 16} : UserRun.AtUser w sig k slot b →
      UserRun.TakeNmi (input e (raiseSignal (sig k) b)) → Cut w e sig start k b
  | user {slot : Fin 16} : UserRun.AtUser w sig k slot b →
      (UserRun.CanFetch e (raiseSignal (sig k) b) →
        @UserInstr.StrongReplay (bindAt e (raiseSignal (sig k) b)) slot
          (UserRun.fetchInput (input e (raiseSignal (sig k) b)))) →
      Cut w e sig start k b

end Kernel.Proofs.Direct.RunNmi
