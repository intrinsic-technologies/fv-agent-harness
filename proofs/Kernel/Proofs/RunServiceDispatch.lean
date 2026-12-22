import Kernel.Proofs.RunServiceGetpid
import Kernel.Proofs.SysTransitionStart
import Kernel.Proofs.TrapLandingCleanCall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall DispatchStep AtDispatchEntry)
open SlotModel.TrapLanding.Debug (Physical)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x y : PlatformState} {h k j n : Nat} {i : Fin 16} {o : StepObs} {ip : Addr}

theorem Scheduled.retiredAt (s : Scheduled e sig b j x)
    (chk : UserRun.Checked w e sig b j x i) (cov : CoveredPrefix e sig b (j+1)) :
    ∃ t, UserRun.Retired w e sig j x i t ∧
      (traceWith e sig b (j+1),obsWith e sig b j) = complete e (raiseSignal (sig j) x) t := by
  have actual := s.actual
  subst x
  obtain ⟨t,r⟩ := chk.attempt.resolve_left fun g => (covered_succ_iff.mp cov).2 g.1
  obtain ⟨state,obs,_⟩ := next_trace (b₀ := b) (k := j) (sig := sig) r.step.retire
  exact ⟨t,r,Prod.ext state obs⟩

theorem QuietCpu.physical (s : Physical w e sig k x y o) : QuietCpu e sig k x y o := by
  refine ⟨s.priv.1,s.device.1,s.device.2,?_⟩
  rcases s with normal | ⟨_,_,entry,pre,eq⟩
  · exact .debug normal.step
  · have result := EgressRun.RegisterStep.user entry.landing.1.world pre.ready.events entry.retirement
    dsimp only at result
    rw [eq] at result
    exact result

theorem QuietCpu.dispatch (s : DispatchStep w e sig k x y o) : QuietCpu e sig k x y o :=
  s.elim (fun p => .physical p) fun r => .kernel r

theorem Marked.enter (a : Marked e sig b h j x) (hb : Booted pin w e b)
    (chk : UserRun.Checked w e sig b j x i) (call : IssuedCall w e sig b j i n ip) :
    ∃ cost, (cost = 0 ∨ cost = 13) ∧
      Resume.PlanCost e sig (Physical w e sig) cost (j+1) (traceWith e sig b (j+1))
        (fun k y => AtDispatchEntry w e sig b j i ip k y ∧ Marked e sig b h k y) := by
  obtain ⟨t,r,eq⟩ := a.toScheduled.retiredAt chk call.covered
  have next : Marked e sig b h (j+1) (traceWith e sig b (j+1)) := by
    rw [show traceWith e sig b (j+1) = (complete e (raiseSignal (sig j) x) t).1 from
      congrArg Prod.fst eq]
    exact a.retire hb r
  obtain ⟨cost,size,plan⟩ := call.entry
  refine ⟨cost,size,plan.history.weaken ?_⟩
  rintro k y ⟨path,_,entry⟩
  exact ⟨entry,Physical.marked path next hb call.covered⟩

theorem Marked.getpid (a : Marked e sig b h j x) (hb : Booted pin w e b)
    (chk : UserRun.Checked w e sig b j x i) (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 31) :
    ∃ cost, (cost = 202 ∨ cost = 215) ∧
      Resume.PlanCost e sig (DispatchStep w e sig) cost (j+1) (traceWith e sig b (j+1))
        (fun l z => Marked e sig b h l z ∧ ∃ k y, j+1 ≤ k ∧
          SlotModel.SysTransition.History.Scheduled w e sig b j i ip k y 202
            (SlotModel.SysTransition.History.pid (traceWith e sig b) j i) l z ∧
          ReceiveInterval e sig b h k y l z) := by
  obtain ⟨cost,size,plan⟩ := a.enter hb chk call
  refine ⟨cost+202,by omega,?_⟩
  apply (plan.history.map (Q := DispatchStep w e sig) (fun _ _ _ _ _ p => .inl p)).bind
  rintro k y ⟨_,lo,entry,pre⟩
  have body := SlotModel.SysTransition.History.getpidPlan entry hb.2.1 nr
  apply (body.map (Q := DispatchStep w e sig) (fun _ _ _ _ _ p => .inr p.request.kernel)).weaken
  intro l z answer
  have fr := answer.frame
  have run := pre.dispatchInterval hb answer.dispatch
  exact ⟨run.finish fr.counters (fun down => fr.flag.trans down),k,y,by omega,answer,run⟩

end Kernel.Proofs.Direct.RunService
