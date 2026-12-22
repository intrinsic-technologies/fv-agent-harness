import Harness.Spec.Agent.Confinement
import Harness.Spec.Agent.ControllerConfig
import Harness.Spec.Controller.Slot
import Harness.Spec.Images.Controller
import Harness.Spec.Images.Service
import Harness.Spec.Images.Tools
import Harness.Spec.Platform.BootDevice

variable [deployment : Harness.Spec.Deployment]

/-! `r.state k` is the machine before step `k`, and `r.obs k` is what step `k` did on the outside.
Slot 0 holds the service, slot 1 the tools, and slot 2 the controller. The statement does not say
whether the network came up, nor that the kernel has already run the controller when user mode is
first reached. -/
set_option autoImplicit false

namespace Harness.Spec.BootWitness

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Execution Kernel.Spec.PageTable Kernel.Spec.PacketFilter
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Statement
open Kernel.Spec.Machine Kernel.Spec.Elf X86.UserProcess
open Harness.Spec.Runtime Harness.Spec.Controller
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.Low
open scoped JobChannel.Startup.Virtual

def witnessMac : MacAddr := ⟨0x52, 0x54, 0, 0x12, 0x34, 0x56⟩

/-- Public, one-byte example of the contents of `/secret/api_token`. -/
def witnessToken : ByteArray := ⟨#[65]⟩

def witnessSignals : SignalSchedule
  | 0 => some .nmi
  | 2 => some (.interrupt 0x31)
  | _ => none

def recordedNetwork (r : KernelRun) (k : Nat) : NicResult :=
  if ramReadU32 (r.state k).cpu.external KernelLinkMap.pinned.nicOnlineFlag = 1
  then .online else .offline

structure BootLaunch (r : KernelRun) (k : Nat) (out : NicResult) : Prop where
  covered : r.Covered k
  first : FirstUser r.state k
  transport : Transport.initialTopology KernelLinkMap.pinned r.state k
  active : c6iMetalLayout.activeSlotOfCR3 (r.state k).cpu.CR3 = some 0
  mapped : serviceStartPageMapped (r.state k)
  confined : ∀ i, userMappingsConfined (r.state k) i
  status : PublishedStatus r.state r.obs k (decide (out = .online))
  page : ramReadBytes (r.state k).cpu.external privatePage.base 4096 =
    startPage r.world.deviceMac (decide (out = .online))
  cleared : ramReadBytes (r.state k).cpu.external bootScratch.base bootScratch.size =
    littleEndianBytes 0 4096
  device : Device.Attached (r.state 0) (Device.Boot.reset r.world)

def firstRequestHeader (ed : JobChannel.Controller.Edition) : JobChannel.Bytes :=
  (JobChannel.Harness.Frame.request
    (JobChannel.Harness.request (JobChannel.Controller.owner ed) [])).header

structure FirstRequestCall (ed : JobChannel.Controller.Edition) (cpu : CoreCPU) : Prop where
  position : cpu.RIP = transferPc (sysOff .request)
  /-- `SYSCALL`. -/
  instruction : SlotCodeIn (codeRange cpu.RIP [0x0f, 0x05]) cpu
  /-- `RAX` = 1 selects `write`. -/
  number : gpr cpu 0 = 1
  /-- Descriptor 1 is the pipe to the service. -/
  descriptor : gpr cpu 7 = 1
  length : gpr cpu 2 = 5
  buffer : Resident cpu.external (gpr cpu 6) (firstRequestHeader ed)

/-- A run of the processor model on the controller's own memory. It is not a part of the
machine run `r`, in which the kernel has not started the controller at step `k`. -/
def ControllerReachesFirstRequest (ed : JobChannel.Controller.Edition) (r : KernelRun) (k : Nat) : Prop :=
  ∃ n > 0, ∃ cpu : CoreCPU, Steps (coreStart r k ed) cpu n ∧ FirstRequestCall ed cpu

structure BootOutcome (ed : JobChannel.Controller.Edition) (r : KernelRun) (sig : SignalSchedule) (k : Nat) : Prop where
  signals : r.signals = sig
  service : r.world.elfService = Harness.Spec.Images.Service.image
  controller : r.world.elfController = JobChannel.Controller.Built.image ed
  tools : r.world.elfTools = JobChannel.HTTPS.Agent.ToolsElf.image
  tokenFile : r.world.payload 3 = witnessToken
  address : r.world.deviceMac = witnessMac
  /-- Status `0x60`: the serial port can take the next byte. -/
  serialReady : ∀ i, r.env.uartStatus i = 0x60
  safe : Harness.Spec.Confinement.ScheduledSafety r
  live : Harness.Spec.Confinement.NoNmiFlood r
  launch : BootLaunch r k (recordedNetwork r k)
  output : ∃ i < k, (r.obs i).uartWrites ≠ []
  request : ControllerReachesFirstRequest ed r k

structure Interrupted (r : KernelRun) : Prop where
  first : NmiPair r 0
  unique : ∀ i, NmiPair r i → i = 0
  irq : (Device.before r 2).cpu.Current_Event = .Interrupt_Event
  vector : (Device.before r 2).cpu.Interrupt_Vector = 0x31
  masked : interruptFlag (Device.before r 2).cpu = 0#1
  retired : Platform.step r.env (Device.before r 2) = .next (r.state 3) (r.obs 2)
  pending : (r.state 3).cpu.Current_Event = .Interrupt_Event
  covered : r.Covered 3

end Harness.Spec.BootWitness
