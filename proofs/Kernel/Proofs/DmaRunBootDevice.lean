import Kernel.Proofs.DmaRunReport
import Kernel.Proofs.DmaRunUnused
import Kernel.Proofs.ConsoleRunReport
import Kernel.Proofs.NicExecOffline
import Kernel.Proofs.AssemblyBootService
import Kernel.Proofs.RunServiceManaged

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open RunService (Scheduled Unused CpuDma Managed CounterBytes)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

inductive BootDevice (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) :
    Bool → Nat → PlatformState → Prop where
  | online {k x} : ReadyBoot e sig b k x → BootDevice e sig b true k x
  | offline {k x} : Unused e sig b k x → BootDevice e sig b false k x

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b x y : PlatformState} {k j : Nat} {up : Bool} {P : Check} {r : Regs} {v : BitVec 32}

theorem scheduled_boot (hb : Booted pin w e b) (path : Span e sig P 0 b k x) :
    Scheduled e sig b k x := by
  have ok := (Service.boot hb).correct
  have init : Scheduled e sig b 0 b := ⟨rfl,(entry hb).step,(Service.boot hb).dma,
    ok.ready.events,ok.ready.fixed,ok.current⟩
  exact init.through path

omit [Kernel.Proofs.NetworkConfig] in
theorem unused_reset (sched : Scheduled e sig b k x) (tx : EgressRun.BeforeTx e sig b k x)
    (dev : x.nic.dev = NicAdmin.ResetPhase.resetting.device) : Unused e sig b k x := by
  refine ⟨sched,tx,?_,.inr dev⟩
  rw [dev]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem BootDevice.reset (hb : Booted pin w e b) (path : Span e sig P 0 b k x)
    (out : NicExec.AtReport w e sig b a r false v k x)
    (dev : x.nic.dev = NicAdmin.ResetPhase.resetting.device) : BootDevice e sig b false k x :=
  .offline (unused_reset (scheduled_boot hb path) out.before dev)

omit [Kernel.Proofs.NetworkConfig] in
theorem BootDevice.scheduled (pre : BootDevice e sig b up k x) : Scheduled e sig b k x := by
  cases pre with
  | online s => exact s.active.scheduled
  | offline s => exact s.toScheduled

omit [Kernel.Proofs.NetworkConfig] in
theorem BootDevice.before (pre : BootDevice e sig b up k x) : EgressRun.BeforeTx e sig b k x := by
  cases pre with
  | online s => exact s.tx
  | offline s => exact s.tx

theorem BootDevice.through (pre : BootDevice e sig b up k x) (hb : Booted pin w e b)
    (path : Span e sig P k x j y)
    (check : ∀ {l u z obs}, P l u z obs → obs.mmioWrites = [] ∧ CpuDma e sig l u)
    (bar : ∀ {l u z obs}, P l u z obs → EgressRun.RegisterStep e sig l u z obs)
    (fr : Frame CounterBytes x.cpu.external y.cpu.external) : BootDevice e sig b up j y := by
  cases pre with
  | online s => exact .online (s.through hb path check bar fr)
  | offline s => exact .offline (s.through hb path fun q => (check q).1)

theorem BootDevice.cover (pre : BootDevice e sig b up k x) (hb : Booted pin w e b)
    (path : Span e sig P k x j y)
    (check : ∀ {l u z obs}, P l u z obs → obs.mmioWrites = [] ∧ CpuDma e sig l u)
    (bar : ∀ {l u z obs}, P l u z obs → EgressRun.RegisterStep e sig l u z obs) :
    Span e sig (RunIngress.BootCheck e sig) k x j y := by
  cases pre with
  | online a =>
    refine a.active.bootSpan hb a.tx (path.map ?_) (path.map ?_)
    · exact fun _ _ _ _ _ h => (check h).2.preserves (check h).1 (bar h)
    · intro _ _ _ _ _ h
      unfold EgressRun.QuietTx Tx.txDoorbellWrites
      rw [(check h).1]
      rfl
  | offline a => exact a.cover hb path fun h => (check h).1

theorem BootDevice.report (pre : BootDevice e sig b up k x) (hb : Booted pin w e b)
    (out : Console.Report.Complete w e sig b up k x j y) : BootDevice e sig b up j y := by
  cases pre with
  | online s => exact .online (s.report hb out.path out.frame)
  | offline s => exact .offline (s.through hb out.path fun q => (check_dma q).1)

end Kernel.Proofs.Direct.DmaRun
