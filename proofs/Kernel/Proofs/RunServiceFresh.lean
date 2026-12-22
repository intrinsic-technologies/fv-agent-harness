import Kernel.Proofs.RunServiceGuarded
import Kernel.Proofs.ScheduleRunLogVisit
import Kernel.Proofs.SysTransitionJournal
import Kernel.Proofs.SysTransitionPidCut

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.Schedule (FreshStep FreshVisit VisitStep Visit LoggedVisit)
open RunService (Registration ServiceInterval)
open SlotModel.SysTransition (ExitRecord PidStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j : Nat} {i : Fin 16} {ip sp ret f : Addr} {l : Nat}

theorem RunService.GuardedCpu.pid {o : StepObs} (hw : valid w)
    (p : PidStep w e sig k x y o) : RunService.GuardedCpu w e sig k x y o := by
  refine ⟨.dispatch p.dispatch,?_,p.beforeStore.cpu,p.beforeStore.skip.flag⟩
  exact p.dispatch.elim (fun s => RunService.physicalNic hw s) fun s => .kernel hw s

namespace Assembly.Device

theorem pidInterval (a : Device w e sig b k x) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b k) (path : Span e sig (PidStep w e sig) k x j y)
    (reg : Registration e sig b k x) : ServiceInterval w e sig b k x j y :=
  a.guardedInterval hb cov (path.map fun _ _ _ _ _ p => .pid hb.1 p) reg

theorem fresh (a : Device w e sig b k x) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b k)
    (path : Span e sig (Schedule.Logged e sig (FreshStep w e sig)) k x j y)
    (out : FreshVisit w e sig i ip sp k x j y)
    (reg : Registration e sig b k x) :
    Device w e sig b j y ∧ Registration e sig b j y :=
  a.guarded hb cov (path.map fun _ _ _ _ _ p => .recordedFresh hb.1 p)
    (RunService.fresh_frame hb.1 out) reg

theorem visit (a : Device w e sig b k x) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b k)
    (path : Span e sig (Schedule.Logged e sig (VisitStep w e sig i)) k x j y)
    (out : Visit w e sig i ip sp k x j y)
    (reg : Registration e sig b k x) :
    Device w e sig b j y ∧ Registration e sig b j y := by
  have cut := a.visitInterval hb cov path reg
  have frame := RunService.visit_frame hb.1 out
  exact ⟨cut.finish (frame.mono fun _ hp => .inl hp),cut.registration⟩

theorem loggedVisit (a : Device w e sig b k x) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b k) (out : LoggedVisit w e sig i ip sp k x j y)
    (reg : Registration e sig b k x) :
    Device w e sig b j y ∧ Registration e sig b j y := by
  obtain ⟨_,_,_,_,before,switched,last,entered⟩ := out
  obtain ⟨mid,admin⟩ := a.change hb cov before switched reg
  exact mid.fresh hb (before.traced a.scheduled.actual cov).1 last entered admin

theorem exitInterval (a : Device w e sig b k x) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b k) (path : Span e sig (ExitRecord w e sig i f) k x j y)
    (reg : Registration e sig b k x) : ServiceInterval w e sig b k x j y :=
  a.guardedInterval hb cov (path.map fun _ _ _ _ _ p => .exit hb.1 p.1.1 p.1.2.safe) reg

end Assembly.Device
end Kernel.Proofs.Direct
