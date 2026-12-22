import Kernel.Proofs.DmaRunDispatch
import Kernel.Proofs.DmaRunDualSwitch
import Kernel.Proofs.DmaRunDualIret
import Kernel.Proofs.ScheduleRunVisit
import Kernel.Proofs.SysTransitionPidFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun.Dual
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open ProcessRun (field lm)
open SlotModel.SysTransition (PidVisit slotNum pidValue)
open SlotModel.Schedule (Visit VisitStep Parked ChangeBytes successor change_to_user modeAddr owner)
open RunService (QuietCpu Unused Managed AcqSafe)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {up : Bool} {j k l n : Nat} {i : Fin 16} {pid : BitVec 32}
  {ip entry sp : Addr} {o : StepObs}

private theorem visit_cpu (env : EnvValid c6iMetalLayout e) (s : VisitStep w e sig i k x y o) :
    QuietCpu e sig k x y o := by
  rcases s with change | post
  · exact .change env change.check
  · exact post.checked.elim (fun h => .kernel h) fun h => .control h.1 h.2.1

theorem visit (a : Dual up e sig b k x) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b k)
    (ctx : RoleLoader.Context x.cpu.external (successor i) entry sp)
    (saved : Parked i pid (pid.setWidth 64) x.cpu.external)
    (out : Visit w e sig i entry sp k x l y) :
    Dual up e sig b l y ∧ Parked i pid (pid.setWidth 64) y.cpu.external ∧
      successor i ≠ i ∧ regRax y.cpu = 0 := by
  obtain ⟨_,_,_,_,path,switched,_,freshVisit⟩ := out
  have mid := a.change (i := i) hb cov (path.map fun _ _ _ _ _ s => s.check)
    (switched.frame.mono fun _ hp => ChangeBytes.driver i hp)
  obtain ⟨_,_,_,_,ordinary,_,restore,pop,mt,last,ret,_⟩ := freshVisit
  exact mid.fresh hb (path.traced a.actual cov).1 (switched.context ctx)
    (switched.parked saved) ordinary restore pop mt (last.map fun _ _ _ _ _ s => s.checked)
    ret.entered

theorem visit_acq (a : Dual up e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig (VisitStep w e sig i) k x l y) :
    Frame AcqArea x.cpu.external y.cpu.external := by
  have start := userScheduled (a.boundary (w := w))
  have empty : x.nic.dev.ctrl.adminTail = none := by
    cases up
    · exact (Unused.device a).admin
    · exact (Managed.toMarked a).toBetween.device.admin
  refine (AcqSafe.through start.dma empty (a.acqChecks hb path ?_)).2
  intro _ _ _ _ s
  have q := visit_cpu hb.2.1 s
  exact ⟨q.cpu.acq q.empty,q.cpu.preserves q.empty q.register,q.empty⟩

end Kernel.Proofs.Direct.DmaRun.Dual
