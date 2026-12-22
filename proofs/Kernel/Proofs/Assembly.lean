import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.GuaranteeReduction
import Kernel.Proofs.BootContinuationFirst
import Kernel.Proofs.UserRunRestart
import Kernel.Proofs.UserRunInterval
import Kernel.Proofs.IngressRunMaskActual
import Kernel.Proofs.ConsoleRunReportCheck
import Kernel.Proofs.RegistryLaunchPlan
import Kernel.Proofs.SysTransitionStart
import Kernel.Proofs.SysTransitionSchedule
import Kernel.Proofs.SysTransitionDelivery
import Kernel.Proofs.RunNmiInterval
import Kernel.Proofs.RunServiceAcq
import Kernel.Proofs.RunServiceRingRule
import Kernel.Proofs.FsRunChannels
import Kernel.Proofs.ProcessDescriptorsKeep
import Kernel.Proofs.FsRunEnds
import Kernel.Proofs.FsRunRefs
import Kernel.Proofs.KernelTables.RuntimeFdTables
import Kernel.Proofs.RamfsScheduled
import Kernel.Proofs.RamfsThroughNicFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

inductive Device (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) : Prop where
  | offline : RunService.Unused e sig b k x → Device w e sig b k x
  | online {h : Nat} : RunService.Marked e sig b h k x → Device w e sig b k x
  | teardown {h : Nat} : RunService.Runtime e sig b h k x →
      EgressRun.UserDebt w (traceWith e sig b) (obsWith e sig b) k x → Device w e sig b k x

structure Commons (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) : Prop where
  roles : ProcessRun.Roles (traceWith e sig b) k
  channels : ∃ owner, FsRun.Channels (traceWith e sig b) k owner
  files : KernelObjects.FdPipe.FdTables x.cpu.external
  balanced : FsRun.Balanced x.cpu.external
  ends : FsRun.Ends x.cpu.external
  tables : UserRun.TableFrame b x
  memory : UserRun.UserMemory x.cpu.external
  device : Device w e sig b k x
  fixed : ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) k

structure User (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) (i : Fin 16) : Prop where
  cpu : UserRun.AtUser w sig k i x
  system : Commons w e sig b k x
  runnable : ProcessRun.field x i ProcessRun.lm.procStateOff = 1
  current : ramReadU32 x.cpu.external ProcessRun.lm.currentSlotAddr = i.val.toUInt32

inductive Stop (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Nat → PlatformState → Prop where
  | paging {k} : RunCold.Exit w e sig b k → Stop w e sig b k (traceWith e sig b k)
  | ramfs {k j x} : Ramfs.Returned w e sig b j k x → Stop w e sig b k x
  | response {k i a x} : RunGuardCold.Response w e sig b i a k x →
      Ramfs.Ready w x.cpu.external → Stop w e sig b k x
  | user {k x i} : User w e sig b k x i → Stop w e sig b k x
  | syscall {k x i n ip} : User w e sig b k x i → traceWith e sig b k = x →
      SlotModel.SysTransition.IssuedCall w e sig b k i n ip →
      Stop w e sig b (k+1) (traceWith e sig b (k+1))
  | trap {k x y i o} : User w e sig b k x i → traceWith e sig b k = x →
      UserRun.Transition w e sig b k x i y o → UserRun.AtTrap w sig (k+1) i y →
      Stop w e sig b (k+1) y
  | userNmi {k x y z i o r} : User w e sig b k x i → traceWith e sig b k = x →
      RunNmi.UserRoundTrip i w e sig k x y z o r → Stop w e sig b (k+1) y

structure Tick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x y : PlatformState) (o : StepObs) : Prop where
  kernel : x.cpu.CPL = 0
  control : RunControl x
  step : RunEdge w e sig k x y o
  replay : BootPair.ModelReplay w e sig k x
  uart : o.uartWrites = [] ∨ Console.Report.Check Kernel.Proofs.selectedDestination w e sig b k x y o

structure Segment (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (a : PlatformState) (Z : Resume.Post) : Prop where
  plan : Resume.PrefixPlan e sig (Tick w e sig b) i a Z
  finish : ∀ {j c}, Z j c → RunControl c ∧ Stop w e sig b j c

inductive Active (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) : Prop where
  | stop : Stop w e sig b k x → Active w e sig b k x
  | during {i a Z} : Segment w e sig b i a Z → RunNmi.During e sig b i a 0 Z k →
      traceWith e sig b k = x → Active w e sig b k x

abbrev ExecutionInvariant : Invariant := RunPrefix (RunCold.InPhase Active)
abbrev IngressCondition : RunIngress.Strengthening := RunIngress.FilterControl
abbrev ConsoleInvariant : Invariant := ExecutionInvariant

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b x y a : PlatformState} {k i : Nat} {Z : Resume.Post}

theorem Device.boundary (d : Device w e sig b k x) : RunService.UserBoundary w e sig b k x := by
  cases d with
  | offline h => exact .unused h
  | online h => exact .between h.toBetween
  | teardown h debt => exact .teardown h debt

end Kernel.Proofs.Direct.Assembly
