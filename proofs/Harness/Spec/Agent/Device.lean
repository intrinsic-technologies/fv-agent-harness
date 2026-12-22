import Harness.Spec.Platform.Schedule
import Harness.Spec.Platform.BootDevice
import Harness.Spec.Channel.HTTPS.Privacy

variable [deployment : Harness.Spec.Deployment]
set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.Device
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
open Harness.Spec.Runtime Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement
open Disclosure

def prints (e : PlatformEnv) (s : PlatformState) : Nat :=
  match (processor e s).1 with
  | some (.next _) => (processor e s).2.length
  | _ => 0

def Report.Selected (x : Report) (r : KernelRun) (n : Nat) : Prop :=
  ∀ j < n, (r.state j).cpu.RIP = KernelLinkMap.pinned.bootReportEntryPc → (r.state j).cpu.CPL = 0 →
    (∀ regs, ((r.env.staticBindings.processor.cpuidBinding.call 1 0).run
      (r.state j).cpu) = (.ok regs,(r.state j).cpu) → regs.2.2.1.getLsbD 31 = x.hv) ∧
    PublishedStatus r.state r.obs j x.online ∧
    (ramReadU16 (r.state j).cpu.external KernelLinkMap.pinned.adminCountAddr).toNat = x.commands.val

structure Action (σ : Type) where
  next : σ
  input : External
  writes : Stores
  count : Nat

structure Driver (σ : Type) where
  mac : PacketFilter.MacAddr
  initial : Bus
  report : Report
  start : σ
  act : σ → Bus → Pulse → Action σ

structure Monitor (σ : Type) where
  state : σ
  bus : Bus
  used : Nat

def Driver.init {σ : Type} (d : Driver σ) : Monitor σ := ⟨d.start,d.initial,0⟩

def Driver.update {σ : Type} (d : Driver σ) (m : Monitor σ) (a : Action σ) : Monitor σ × StepObs :=
  let dev := advance m.bus a.input a.writes
  let uart := ((d.report.data d.mac).drop m.used).take a.count
  (⟨a.next,dev.1,m.used+a.count⟩,{ dev.2 with uartWrites := uart })

def Driver.step {σ : Type} (d : Driver σ) (m : Monitor σ) (p : Pulse) :=
  d.update m (d.act m.state m.bus p)

def Driver.play {σ : Type} (d : Driver σ) (m : Monitor σ) : List Pulse → List StepObs
  | [] => []
  | p :: ps =>
    let next := d.step m p
    next.2 :: d.play next.1 ps

def Driver.render {σ : Type} (d : Driver σ) (ps : List Pulse) := d.play d.init ps

structure Synced {σ : Type} (m : Monitor σ) (r : KernelRun) (n : Nat) : Prop where
  device : Attached (r.state n) m.bus
  used : m.used = (serial r n).length

structure Driven {σ : Type} (a : Action σ) (b : Bus) (r : KernelRun) (n : Nat) : Prop where
  environment : a.input = Device.environment r.env b.index
  cpu : Issues r n b a.writes
  count : a.count = prints r.env (before r n)

structure StepOK (r : KernelRun) (n : Nat) : Prop where
  retired : Platform.step r.env (before r n) = .next (r.state (n+1)) (r.obs n)
  ports : (r.obs n).portReads = [] ∧ (r.obs n).portWrites = []
  reads : ReadsConfined r.env (before r n)

inductive Tracks {σ : Type} (d : Driver σ) (r : KernelRun) : Nat → Monitor σ → List Pulse → Prop
  | nil {i b} : Tracks d r i b []
  | cons {i b x xs} :
      Driven (d.act b.state b.bus x) b.bus r i →
      Tracks d r (i+1) (d.step b x).1 xs → Tracks d r i b (x :: xs)

structure Controlled {σ : Type} (d : Driver σ) (r : KernelRun) (ps : List Pulse) : Prop where
  mac : d.mac = r.world.deviceMac
  initial : d.initial = Boot.reset r.world
  profile : d.report.Selected r ps.length
  driver : Tracks d r 0 d.init ps
  covered : r.Covered ps.length

end JobChannel.HTTPS.Agent.Device
