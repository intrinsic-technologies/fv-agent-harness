import Kernel.Proofs.KeyWipeBridgePlan
import Kernel.Proofs.KeyStageLaunch
import Kernel.Proofs.KeyColdJournalLaunchScheduler
import Kernel.Proofs.ScheduleRunStartupRegistry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable (privatePage)
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w w' : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {online : Bool}
variable {a b b' c d x y z : PlatformState} {i j j' k m n : Nat} {o r : StepObs}

def StartupCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  Registry.PC.protect (Schedule.StartDetail w e sig)

theorem StartupCheck.uniform (h : StartupCheck w e sig i a c o) :
    let u := raiseSignal (sig i) a
    valid w ∧ u.nic.cfg.dma = c6iMetalLayout.nicDma ∧ u.nic.cfg.mmioBase = w.nicMmioBase ∧
      ∃ t, InterruptReplay.Uniform e u t := by
  let u := raiseSignal (sig i) a
  have ip : u.cpu.RIP = a.cpu.RIP := congrArg View.pc (view_raise (sig i) a)
  have regs : u.cpu.GPR = a.cpu.GPR := congrArg View.regs (view_raise (sig i) a)
  have ram : u.cpu.external = a.cpu.external := (raised_fields (sig i) a).2.2.2.2.1
  cases h.1.instruction with
  | kernel step => exact LaunchChecked.uniform ⟨.inl step,h.2⟩
  | base step loc =>
    have ready := step.ready.raise (sig i)
    have mt : Matches (view a) (view u) := by
      unfold u
      rw [view_raise]
      exact .refl _
    exact ⟨ready.world,ready.dma,ready.bar,_,(loc.transfer mt).uniform (ready.cpuInput step.clear)
      ready.vmx⟩
  | @null d step loc =>
    have ready := step.ready.raise (sig i)
    have data := SlotModel.DataKept.raise a (sig i)
    have atU : Schedule.NullAt u d := ⟨ip.trans loc.pc,by rw [regs,loc.ax],
      data.segments loc.seg⟩
    exact ⟨ready.world,ready.dma,ready.bar,_,atU.uniform (ready.cpuInput step.clear)⟩
  | @switched slot action =>
    have ready := action.control.ready.raise (sig i)
    have src : u.cpu.GPR[7] = Schedule.root slot := by rw [regs,action.src]
    have target : Schedule.Installed u.cpu.external slot := ram.symm ▸ action.target
    exact ⟨ready.world,ready.dma,ready.bar,_,Schedule.switch_uniform
      (ready.cpuInput action.control.clear) (ip.trans action.pc) ready.vmx src target⟩
  | @restore slot pre clear pc source image =>
    have ready := pre.raise (sig i)
    have src : u.cpu.GPR[7] = FxState.slot slot := by rw [regs,source]
    have valid : FxState.ValidSlot u.cpu.external slot := ram.symm ▸ image
    exact ⟨ready.world,ready.dma,ready.bar,_,FxState.restore_uniform
      (ready.cpuInput clear) (ip.trans pc) slot src valid⟩

def WipeRestore (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) :
    Resume.Post := fun i a =>
  ∃ online ip sp, ForRestore w e sig b online ip sp i a ∧ ip.toNat < 2^47 ∧ sp.toNat < 2^47 ∧
    Registry.PC.Before (traceWith e sig b) i ∧ Journals e sig b i

theorem WipeLaunch.toRestore (h : WipeLaunch w e sig b online i a) (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (StartupCheck w e sig) 86 i a (WipeRestore w e sig b) := by
  have plan := h.scheduled.startupPlan he h.pc h.sp h.initial.counters h.initial.run
    (h.initial.context .service)
  apply plan.history.weaken
  rintro j c ⟨path,_,scheduled,out⟩
  have hist := h.journals.span h.scheduled.state path (fun chk _ => Clean.launch chk.1.launch)
  exact ⟨online,_,_,⟨scheduled,out.atRestore.pc,out.atRestore.saved.off,out.atRestore.saved.tf,
    out.atRestore.sp,out.outer,out.context,out.root,out.atRestore.active⟩,
    RoleLoader.Role.entryLow .service h.scheduled.ready.world,by decide,
    h.prior.through h.scheduled.state h.scheduled.covered path,hist⟩

def WipeKernel (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y out => Clean e sig k x y out ∧ x.cpu.CPL = 0

theorem WipeEntry.toRestoreChecked (h : WipeEntry w e sig b online i a)
    (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (WipeKernel e sig) 92 i a (WipeRestore w e sig b) := by
  have start := (h.plan he).map (Q := WipeKernel e sig) fun _ _ _ _ _ chk =>
    ⟨Clean.wipeStep chk,chk.cpu.1⟩
  refine start.bind (m := 86) fun done => ?_
  exact (done.2.toRestore he).map fun _ _ _ _ _ chk => ⟨Clean.launch chk.1.launch,chk.1.priv.1⟩

end Kernel.Proofs.Direct.KeyHandoff
