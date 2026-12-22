import Kernel.Proofs.KeyHandoffInteriorDispatch
import Kernel.Proofs.KeyHandoffInteriorStartup
import Kernel.Proofs.ScheduleRunLogVisit
import Kernel.Proofs.SysTransitionPidCut

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a : PlatformState} {i : Fin 16} {j k n : Nat} {o : StepObs} {ip : Addr}
  {P : Check} {R Z : Resume.Post}

open SlotModel.Schedule (successor VisitStep FreshStep LoggedVisit)
open SlotModel.SysTransition (IssuedCall PidStep PidVisit Queued slotNum)
open Schedule (Logged)

variable {sp r : Addr}

theorem GuardCheck.startup (step : StartupCheck w e sig k x y o)
    (edge : Edge e sig k x y o) : GuardCheck e sig k x y o := by
  obtain ⟨hw,dma,bar,_,bus⟩ := step.uniform
  unfold GuardCheck
  rw [← (raised_fields (sig k) x).2.2.2.2.1]
  exact uniform hw dma bar bus edge

theorem GuardCheck.save (step : Schedule.SaveCheck w e sig i k x y o)
    (he : EnvValid c6iMetalLayout e) (edge : Edge e sig k x y o) :
    GuardCheck e sig k x y o := by
  rcases step with block | ⟨ready,clear,pc,arg,_⟩
  · exact kernel_checked block
  let a := raiseSignal (sig k) x
  have regs : a.cpu.GPR = x.cpu.GPR := congrArg View.regs (view_raise (sig k) x)
  have src : a.cpu.GPR[7] = FxState.slot i := by rw [regs,arg]
  have ip : a.cpu.RIP = x.cpu.RIP := congrArg View.pc (view_raise (sig k) x)
  exact scheduled_uniform ready.world ready.dma ready.bar
    (FxState.save_uniform ((ready.raise (sig k)).cpuInput clear) (ip.trans pc) i src
      (FxState.Save.canonical he a)) edge

theorem GuardCheck.change (step : Logged e sig (Schedule.ChangeDetail w e sig i) k x y o)
    (he : EnvValid c6iMetalLayout e) (edge : Edge e sig k x y o) :
    GuardCheck e sig k x y o := by
  rcases step.1.1 with save | start
  · exact GuardCheck.save save he edge
  · exact GuardCheck.startup ⟨start,step.2⟩ edge

theorem GuardCheck.fresh (step : FreshStep w e sig k x y o) : GuardCheck e sig k x y o := by
  rcases step with block | pause | ⟨ctl,_,_,_,_,_,site⟩
  · exact kernel_checked block
  · exact kernel_checked (.inl pause)
  · exact control_uniform ctl site.uniform

theorem GuardCheck.visit (step : Logged e sig (VisitStep w e sig i) k x y o)
    (he : EnvValid c6iMetalLayout e) (edge : Edge e sig k x y o) :
    GuardCheck e sig k x y o := by
  rcases step.1.1 with change | fresh
  · exact GuardCheck.change ⟨⟨change,step.1.2⟩,step.2⟩ he edge
  · exact GuardCheck.fresh fresh

theorem GuardCheck.pid (step : PidStep w e sig k x y o) : GuardCheck e sig k x y o :=
  GuardCheck.dispatch step.dispatch

theorem getpid_logged (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 31) :
    ∃ cost, (cost = 202 ∨ cost = 215) ∧
      Resume.PlanCost e sig (withGuard e sig (PidStep w e sig)) cost (j+1)
        (traceWith e sig b (j+1)) (PidVisit w e sig b j n i ip) := by
  obtain ⟨m,size,path⟩ := call.getpidHistory nr
  exact ⟨m,size,path.map fun _ _ _ _ _ step => ⟨step,GuardCheck.pid step⟩⟩

structure FreshPeer (i : Fin 16) (x : PlatformState) (ip sp : Addr) : Prop where
  owned : SlotModel.Schedule.owner x.cpu.external = (slotNum i).setWidth 32
  runnable : memLoad x.cpu.external (ProcessRun.fieldAddr (successor i) 688) 32 = 1
  context : RoleLoader.Context x.cpu.external (successor i) ip sp
  ipLow : ip.toNat < 2^47
  spLow : sp.toNat < 2^47

theorem FreshPeer.switch (peer : FreshPeer i x ip sp)
    (he : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e i x)
    (pc : SlotModel.SysTransition.AtSchedule (view x))
    (cur : SlotModel.Schedule.current x.cpu.external = (slotNum i).setWidth 32) :
    Resume.PlanCost e sig (withGuard e sig (Logged e sig (VisitStep w e sig i))) 240 k x
      (LoggedVisit w e sig i ip sp k x) := by
  have plan := SlotModel.Schedule.switch_visit (k := k) (sig := sig) he sel pc cur
    peer.owned peer.runnable peer.context peer.ipLow peer.spLow
  exact plan.map fun _ _ _ _ edge step => ⟨step,GuardCheck.visit step he edge⟩

theorem FreshPeer.kernel (peer : FreshPeer i x ip sp) (he : EnvValid c6iMetalLayout e)
    (q : Queued w e (traceWith e sig b) j i r x) : KernelPath e sig k x := by
  have plan := peer.switch (k := k) (sig := sig) he q.selected q.answer.toAtSchedule q.currentWord
  apply KernelPath.guarded plan.toPrefix
  intro _ _ _ out
  obtain ⟨_,_,_,_,_,_,_,fresh⟩ := out.visit
  exact Resume.PrefixPlan.here fresh.ready.1.slot.user.cpl

end Kernel.Proofs.Direct.KeyHandoff
