import Kernel.Proofs.ProcessFilePoolPlanSpec
import Kernel.Proofs.ProcessFilePoolOpen
import Kernel.Proofs.ProcessFilesPool

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool

open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open Assembly.Slice (AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j t n num : Nat} {v : Fin 16} {ip : Addr}

theorem dispatchPlan (route : Dispatch) (ent : PhysicalEntry LiveQueueVisits w e sig b j v)
    (call : IssuedCall w e sig b j v n ip)
    (nr : ProcessView.nr (traceWith e sig b) j = num) (small : num < 34) :
    Resume.PrefixPlan e sig Tick (j+1) (traceWith e sig b (j+1))
      (ProcessFiles.Routed w e sig b j v ip num) := by
  apply (route call nr small).map
  intro k a c obs _ h
  have pid : SlotModel.SysTransition.PidStep w e sig k a c obs :=
    h.1.1.elim (fun g => .inl g.1.1) (fun f => .inr f.1.1.1)
  refine ⟨h.1.2.1,?_,ProcessFiles.dispatchPool ent.here.boot.1 pid.dispatch⟩
  intro p hp
  rcases hp with hmeta | fd | ⟨o,desc⟩ | ⟨q,pipe⟩
  · exact h.2 p hmeta
  · exact pid.files p (.inl fd)
  · unfold Window at desc
    exact pid.files p (.inr ⟨by omega,by omega⟩)
  unfold Window at pipe
  exact pid.files p (.inr ⟨by omega,by omega⟩)

theorem fromPlan (schedule : AnswerSchedule) (ent : PhysicalEntry LiveQueueVisits w e sig b j v)
    (cov : CoveredPrefix e sig b t) (part : Interval (traceWith e sig b) j t)
    (plan : Resume.PrefixPlan e sig Tick (j+1) (traceWith e sig b (j+1))
      (AnswerStop w e sig b j v)) : Keeps (traceWith e sig b) (j+1) t := by
  obtain ⟨l,x,path,lt,stop⟩ := KeyHandoff.before_user plan rfl ent.here.covered
    (fun h => h.1) part.order part.user
  have jl : j+1 ≤ l := path.fold (fun k _ => j+1 ≤ k) (Nat.le_refl _)
    fun _ _ _ _ prior _ _ => Nat.le.step prior
  obtain ⟨_,actual,ticks⟩ := path.traced rfl ent.here.covered
  have pre : Keeps (traceWith e sig b) (j+1) l := keepsOfFrames fun k lo hi =>
    (ticks k lo hi).2.1.mono fun _ hp => tableBytes hp
  intro fd o u held
  exact pre.trans (schedule ent stop actual cov jl lt
    (fun r low high => part.quiet r (by omega) high) part.user
    (fun r low high => part.live r (by omega) high)) jl held

theorem numberRow (schedule : AnswerSchedule) (plan : NumberPlan num) :
    Row (fun nr => nr = num) := by
  unfold Row
  dsimp only
  intro w e sig b j i n ip t ent call nr cov part _ fd o u held
  exact fromPlan schedule ent cov part (plan ent call nr) held

end Kernel.Proofs.Direct.ProcessFilePool
