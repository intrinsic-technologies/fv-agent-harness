import Kernel.Proofs.DmaRunBootChecks
import Kernel.Proofs.RunServiceMarked
import Kernel.Proofs.ConsoleRunController
import Kernel.Proofs.EgressRunRegisters

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open RunService (CpuDma Initialized Counters CounterBytes BootRx Marked AcqSafe)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure ReadyBoot (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (x : PlatformState) : Prop extends Initialized e sig b k x where
  words : Counters x.cpu.external 0
  markers : Markers x.cpu.external
  registered : EgressRun.Registered x

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b x y z : PlatformState} {i k j t : Nat} {o : StepObs} {P : Check}

omit [Kernel.Proofs.NetworkConfig] in
theorem ReadyBoot.online (rx : BootRx e sig b k x)
    (before : EgressRun.BeforeTx e sig b k x)
    (status : Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) k true)
    (clear : Markers x.cpu.external) (regs : EgressRun.Registered x) : ReadyBoot e sig b k x := by
  have ctl := status.controller rfl
  have hw := ctl.live
  have idle := ctl.idle
  have paid := ctl.pending.budget
  rw [before.state] at hw idle paid
  exact ⟨⟨rx.active,before,hw,idle.read,idle.admin,paid⟩,rx.words,clear,regs⟩

theorem ReadyBoot.through (a : ReadyBoot e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig P k x j y)
    (check : ∀ {l u v obs}, P l u v obs → obs.mmioWrites = [] ∧ CpuDma e sig l u)
    (bar : ∀ {l u v obs}, P l u v obs → EgressRun.RegisterStep e sig l u v obs)
    (frame : Frame CounterBytes x.cpu.external y.cpu.external) :
    ReadyBoot e sig b j y := by
  have safe := a.active.acqChecks path fun hit =>
    ⟨(check hit).2.acq (check hit).1,(check hit).2.preserves (check hit).1 (bar hit)⟩
  refine ⟨a.toInitialized.through hb (path.map ?_),a.words.frame frame,
    a.markers.frame (AcqSafe.through a.active.scheduled.dma a.admin safe).2,a.registered.through path bar⟩
  intro l u v obs _ hit
  exact ⟨(check hit).2.preserves (check hit).1 (bar hit),(check hit).1⟩

theorem quiet_dma (q : NicExec.Quiet w e sig k x y o) : CpuDma e sig k x := by
  have log := RunMac.quiet q
  apply RunService.cpu_frame log.replay
  intro p u mem hp
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000 at hp
  rcases log.bound _ _ mem with ws|irq
  · unfold Workspace at ws
    omega
  · rw [InterruptFrame.inside] at irq
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem register_step (frame : Console.BarFrame e sig k x) (empty : o.mmioWrites = []) :
    EgressRun.RegisterStep e sig k x y o := by
  obtain ⟨_,m,ret,bar⟩ := frame
  refine ⟨?_,m,ret,bar.mono fun _ hp => (EgressRun.config_rest x.nic.cfg hp).1⟩
  rw [empty]
  intro _ hit
  contradiction

theorem ReadyBoot.quiet (a : ReadyBoot e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig (NicExec.Quiet w e sig) k x j y)
    (frame : Frame CounterBytes x.cpu.external y.cpu.external) :
    ReadyBoot e sig b j y :=
  a.through hb path (fun hit => ⟨hit.tracked.quiet.2.2,quiet_dma hit⟩)
    (fun hit => register_step (Console.quiet_bar hit) hit.tracked.quiet.2.2) frame

end Kernel.Proofs.Direct.DmaRun
