import Kernel.Proofs.Assembly
import Kernel.Proofs.ScheduleRunNextUser

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {o : StepObs} {i : Fin 16}

abbrev Location (sig : SignalSchedule) (k : Nat) (b c : PlatformState) : Prop :=
  RunControl b ∨ (interruptFlag b.cpu = 0 ∧ Resume.Pending (raiseSignal (sig k) b) ∧
    Resume.Delivered b c)

omit [Kernel.Proofs.NetworkConfig] in
theorem Location.control (h : Location sig k b c)
    (site : Resume.Pending (raiseSignal (sig k) b) → Resume.Delivered b c → inText b.cpu.RIP) :
    RunControl b :=
  h.elim id fun p => ⟨fun _ => site p.2.1 p.2.2,p.1⟩

theorem kernel_location (s : SlotModel.KernelChecked w e sig k b c o) : Location sig k b c := by
  rcases s with pause | ⟨_,ret⟩
  · cases pause with
    | enter p => exact .inr ⟨p.before.masked,p.consumes.1,p.trip.block⟩
    | leave p =>
      refine .inl ⟨?_,?_⟩
      · intro _
        rw [p.trip.delivery.rip]
        exact ⟨by decide,by decide⟩
      · have eq := SlotModel.stepCpu p.trip.enter (RunNmi.uniform_enter p.prepared).1
        exact (congrArg interruptFlag eq).trans (RunNmi.enter_masked e _)
  · exact .inl ⟨fun _ => ret.site.bytes.1,ret.before.masked⟩

theorem StartOp.location (s : StartOp w e sig k b c o) : Location sig k b c := by
  cases s with
  | kernel h => exact kernel_location h
  | base step loc => exact .inl ⟨fun _ => loc.site.encoded.1,step.ready.masked⟩
  | @null d step loc =>
    exact .inl ⟨fun _ => loc.pc.symm ▸ (null_encoded d).1,step.ready.masked⟩
  | switched act =>
    exact .inl ⟨fun _ => by rw [act.pc]; exact ⟨by decide,by decide⟩,act.control.ready.masked⟩
  | restore ready _ pc _ _ => exact .inl ⟨fun _ => pc.symm ▸ FxState.restore_code.1,ready.masked⟩

theorem ChangeDetail.location (s : ChangeDetail w e sig i k b c o) : Location sig k b c := by
  rcases s with (step | ⟨ready,_,pc,_,_⟩) | start
  · exact kernel_location step
  · exact .inl ⟨fun _ => pc.symm ▸ FxState.save_code.1,ready.masked⟩
  · exact start.instruction.location

theorem StartDetail.tick (s : StartDetail w e sig k b c o) (model : PlatformState)
    (site : Resume.Pending (raiseSignal (sig k) b) → Resume.Delivered b c → inText b.cpu.RIP) :
    Assembly.Tick w e sig model k b c o :=
  ⟨s.priv.1,s.instruction.location.control site,s.toStartCheck.run,
    s.launch.modelReplay,.inl s.launch.live.uart⟩

theorem ChangeDetail.tick (s : ChangeDetail w e sig i k b c o) (model : PlatformState)
    (site : Resume.Pending (raiseSignal (sig k) b) → Resume.Delivered b c → inText b.cpu.RIP) :
    Assembly.Tick w e sig model k b c o :=
  ⟨s.check.priv.1,s.location.control site,s.check.run,s.check.modelReplay,.inl s.check.live.uart⟩

theorem UserReturn.IretCheck.location (s : UserReturn.IretCheck w e sig k b c o) :
    Location sig k b c := by
  rcases s with pause | ⟨ctl,_,_,ip,sp,fl,atIret⟩
  · exact kernel_location (.inl pause)
  have pc : b.cpu.RIP = 0x2071c6 :=
    (congrArg View.pc (view_raise (sig k) b)).symm.trans atIret.pc
  exact .inl ⟨fun _ => pc.symm ▸ UserReturn.encoded.1,ctl.ready.masked⟩

end Kernel.Proofs.Direct.Schedule

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 250000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {o : StepObs} {i : Fin 16} {v : Addr}

theorem FreshStep.location (s : FreshStep w e sig k b c o) : Location sig k b c :=
  s.elim kernel_location UserReturn.IretCheck.location

theorem FreshStep.live (s : FreshStep w e sig k b c o) : Live.Tracked w e sig k b c o :=
  s.checked.elim KernelChecked.live fun h => h.1.live

theorem FreshStep.tick (s : FreshStep w e sig k b c o) (model : PlatformState)
    (site : Resume.Pending (raiseSignal (sig k) b) → Resume.Delivered b c → inText b.cpu.RIP) :
    Assembly.Tick w e sig model k b c o :=
  ⟨s.checked.priv,s.location.control site,s.checked.run,s.checked.modelReplay,.inl s.live.uart⟩

end Kernel.Proofs.Direct.SlotModel.Schedule
