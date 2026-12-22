import Kernel.Proofs.RunServiceManaged
import Kernel.Proofs.DmaRunReadyBoot
import Kernel.Proofs.ScheduleRunStartup
import Kernel.Proofs.ScheduleRunSwitchCall
import Kernel.Proofs.ScheduleRunExitSwitch
import Kernel.Proofs.FxStateFrames
import Kernel.Proofs.ScheduleRunFxKeep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure QuietCpu (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (x y : PlatformState) (o : StepObs) : Prop where
  priv : x.cpu.CPL = 0
  empty : o.mmioWrites = []
  cpu : CpuDma e sig k x
  register : EgressRun.RegisterStep e sig k x y o

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j h : Nat} {o : StepObs} {K : Check}
  {i : Fin 16} {u : Option (Fin 16)} {ret p : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem QuietCpu.preserves (s : QuietCpu e sig k x y o) : Preserves e sig k x y o :=
  s.cpu.preserves s.empty s.register

theorem QuietCpu.kernel (s : SlotModel.KernelChecked w e sig k x y o) :
    QuietCpu e sig k x y o :=
  ⟨s.priv.1,s.live.quiet.2.2,.kernel s,.kernel s⟩

theorem QuietCpu.trap (s : SlotModel.Trap.Checked w e sig k x y o) :
    QuietCpu e sig k x y o :=
  ⟨s.priv.1,s.live.quiet.2.2,.trap s,.trap s⟩

theorem QuietCpu.control (s : Schedule.Control w e sig k x y o)
    (log : MacLog.Replays e (raiseSignal (sig k) x)) : QuietCpu e sig k x y o := by
  refine ⟨s.ready.core.priv,s.live.quiet.2.2,.noStores log s.stores,?_,cpu_frame log ?_⟩
  · rw [s.live.quiet.2.2]
    intro _ mem
    contradiction
  · rw [s.stores]
    intro _ _ mem
    contradiction

theorem QuietCpu.start (s : Schedule.StartCheck w e sig k x y o) :
    QuietCpu e sig k x y o :=
  s.launch.elim (fun r => .kernel r) fun r => .control r s.log

theorem QuietCpu.save (env : EnvValid c6iMetalLayout e)
    (s : Schedule.SaveCheck w e sig i k x y o) : QuietCpu e sig k x y o := by
  have log := s.replays env
  rcases s with step | ⟨ready,_,_,_,save⟩
  · exact .kernel step
  have loc : ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig k) x) → p.toNat < 0x62a9f0 := by
    rw [save.stores]
    intro p v mem
    exact (FxState.Save.region_bounds i (FxState.saveJournal_dest _ _ mem)).2
  have idle := save.tracked.quiet.2.2
  refine ⟨ready.core.priv,idle,cpu_frame log ?_,?_,cpu_frame log ?_⟩
  · intro p v hit hp
    have := loc p v hit
    have lo : 0x1600000 ≤ p.toNat := hp.1
    omega
  · rw [idle]
    intro _ mem
    contradiction
  · intro p v hit hp
    have := loc p v hit
    unfold NicBar.ConfigBytes Window at hp
    omega

theorem QuietCpu.change (env : EnvValid c6iMetalLayout e)
    (s : Schedule.SaveCheck w e sig i k x y o ∨ Schedule.StartCheck w e sig k x y o) :
    QuietCpu e sig k x y o :=
  s.elim (fun r => .save env r) fun r => .start r

theorem QuietCpu.trapSwitch (s : Schedule.TrapSwitchCheck w e sig u k x y o) :
    QuietCpu e sig k x y o :=
  s.elim (fun r => .trap r) fun r => .control r.control r.log

theorem Managed.quiet (a : Managed e sig b h k x)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (path : Span e sig K k x j y)
    (step : ∀ {l z t r}, K l z t r → QuietCpu e sig l z t r)
    (fr : Frame DriverWord x.cpu.external y.cpu.external) :
    Managed e sig b h j y :=
  ⟨a.toMarked.through hb cov path
      (fun s => ⟨(step s).priv,(step s).empty,(step s).cpu,(step s).register⟩)
      (fr.mono fun _ hp => .inl hp)
      (fun off => (MacLog.flag_frame fun n => fr _ (.inr ⟨n,rfl⟩)).trans off),
    a.registered.through path fun s => (step s).register⟩

theorem boot_start (a : DmaRun.ReadyBoot e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig (Schedule.StartCheck w e sig) k x j y)
    (fr : Frame CounterBytes x.cpu.external y.cpu.external) :
    DmaRun.ReadyBoot e sig b j y :=
  a.through hb path (fun s => ⟨(QuietCpu.start s).empty,(QuietCpu.start s).cpu⟩)
    (fun s => (QuietCpu.start s).register) fr

theorem Managed.start (a : Managed e sig b h k x)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (path : Span e sig (Schedule.StartCheck w e sig) k x j y)
    (fr : Frame DriverWord x.cpu.external y.cpu.external) :
    Managed e sig b h j y :=
  a.quiet hb cov path (fun s => .start s) fr

theorem Managed.change (a : Managed e sig b h k x)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (path : Span e sig (fun l z t r =>
      Schedule.SaveCheck w e sig i l z t r ∨ Schedule.StartCheck w e sig l z t r) k x j y)
    (fr : Frame DriverWord x.cpu.external y.cpu.external) :
    Managed e sig b h j y :=
  a.quiet hb cov path (fun s => .change hb.2.1 s) fr

omit [Kernel.Proofs.NetworkConfig] in
theorem DriverWord.outsideSave (hp : DriverWord p) (i : Fin 16) : Schedule.OutsideSave i p := by
  refine ⟨hp.input,?_⟩
  intro hit
  have := hp.range
  unfold FxState.Save.region Window at hit
  rw [FxState.slot_nat] at hit
  omega

theorem Managed.save (a : Managed e sig b h k x)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (path : Span e sig (Schedule.SaveCheck w e sig i) k x j y)
    (fr : Frame (Schedule.OutsideSave i) x.cpu.external y.cpu.external) :
    Managed e sig b h j y :=
  a.quiet hb cov path (fun s => .save hb.2.1 s) (fr.mono fun _ hp => DriverWord.outsideSave hp i)

end Kernel.Proofs.Direct.RunService
