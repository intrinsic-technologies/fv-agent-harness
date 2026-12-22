import Kernel.Proofs.ProcessPipeUnselectedParkBound
import Kernel.Proofs.PlanHistory
import Kernel.Proofs.ProcessBoundary
import Kernel.Proofs.ProcessPipeUnselectedBound
import Kernel.Proofs.PipeRetryLift
import Kernel.Proofs.SysTransitionWriteParkReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open SlotModel.Schedule (roundSlot retrySp)
open SlotModel.SysTransition (procWord parkCode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

private theorem retrySource {w e sig b u ret idle first n flag d x l a dir}
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag d x l a)
    (number : (procWord (roundSlot first n) x.cpu.external 14).toNat = scalar dir) :
    SlotModel.HighCert.Ready w e a ∧ ScalarSource w a (roundSlot first n) dir
      (if dir then retrySp idle - 104 else retrySp idle - 56) 0x20858a := by
  cases dir
  · have nr0 : procWord (roundSlot first n) x.cpu.external 14 = 0 :=
      BitVec.eq_of_toNat_eq number
    obtain ⟨ready,call,st,ctx,fs,arg⟩ := SlotModel.SysTransition.ParkHandler.readEntry h nr0
    exact ⟨ready,call,st,ctx,fs,arg,by decide⟩
  have nr1 : procWord (roundSlot first n) x.cpu.external 14 = 1 :=
    BitVec.eq_of_toNat_eq number
  exact SlotModel.SysTransition.ParkHandler.writeEntry h nr1

private theorem retryPlan (plans : ScalarPlans) (liftPlan : PipeRetry.LiftPlan)
    {w e sig b u ret idle first n flag d x l a k dir}
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag d x l a)
    (start : FirstUser (traceWith e sig b) k)
    (number : (procWord (roundSlot first n) x.cpu.external 14).toNat = scalar dir) :
    let i := roundSlot first n
    k ≤ l ∧ traceWith e sig b l = a ∧ ∃ m, 0 < m ∧
      Resume.PlanCost e sig (fun v y z o =>
        ScalarEdge w e sig a i dir v y z o ∧ RunGuardCold.ParkTick w e sig b v y z o) m l a
        (fun r y => RunGuardCold.ParkReturn w e sig b u ret idle flag
          (procWord i x.cpu.external 14) l a m r y ∧ AttemptFrame i a y) := by
  have boot := h.facts.boot
  have sim := ProcessBoundary.replay (sig := sig) boot
  have pre := sim.covered.mpr h.facts.covered
  have actual := (sim.state pre).trans h.facts.actual
  obtain ⟨z,zl,user⟩ := h.facts.seen
  have kl : k ≤ l := Nat.le_trans (Nat.le_of_not_lt fun bad =>
    start.2 z bad (by rw [sim.state (pre.mono zl)]; exact user)) zl
  obtain ⟨ready,src⟩ := retrySource h number
  obtain ⟨m,pos,body⟩ := plans (i := roundSlot first n) (wr := dir)
    (sp := if dir then retrySp idle - 104 else retrySp idle - 56) (ret := 0x20858a)
    boot.2.1 sim pre actual ready h.facts.segments
    (parkCode h.facts) src
  have lifted := liftPlan h number body (fun _ _ _ _ edge => edge.1) (fun _ _ out => out)
  exact ⟨kl,actual,m,pos,lifted.weaken fun out => ⟨out.1,out.2.1⟩⟩

theorem unselectedPlan (plans : ScalarPlans) (liftPlan : PipeRetry.LiftPlan) :
    UnselectedPlan := by
  intro w e sig b u ret idle first n flag d x l a k L dir h
  dsimp only
  intro start cov _ number unrelated
  obtain ⟨kl,actual,m,pos,plan⟩ := retryPlan plans liftPlan h start number
  have sim := ProcessBoundary.replay (sig := sig) h.facts.boot
  refine ⟨m,pos,?_⟩
  refine (plan.history.weaken ?_).map (fun _ _ _ _ _ edge => edge.2)
  rintro r y ⟨path,_,out,frame⟩
  refine ⟨out,frame,fun hi => ?_⟩
  exact scalarNoCommit (w := w) sim (ProcessLaunch.topology h.facts.boot start) start kl
    (Nat.le_refl _) (cov.mono hi) actual unrelated path (fun edge => edge.1)

theorem strongUnselectedRetry (plans : ScalarPlans) (liftPlan : PipeRetry.LiftPlan) :
    StrongUnselectedRetry := by
  intro w e sig b u ret idle first n flag d x l a k dir t p wr xs h
  dsimp only
  intro start number le cov event _ unrelated
  have boot := h.facts.boot
  have sim := ProcessBoundary.replay (sig := sig) boot
  obtain ⟨kl,actual,m,pos,plan⟩ := retryPlan plans liftPlan h start number
  have live := bootAtCommit (ProcessLaunch.topology boot start) start kl le event
  have other : ¬ selected a.cpu.external (roundSlot first n) a.cpu.GPR[6] p dir :=
    fun hit => unrelated p hit live
  obtain ⟨r,lo,hi,path,out,frame⟩ := scalarBeforeCommit (w := w) sim cov actual le event
    other plan (fun edge => edge.1)
  refine ⟨m,r,_,pos,by omega,hi,out,frame,?_⟩
  exact scalarNoCommit (w := w) sim (ProcessLaunch.topology boot start) start kl
    (Nat.le_refl _) (cov.mono (Nat.le_succ_of_le hi)) actual unrelated path (fun edge => edge.1)

end Kernel.Proofs.Direct.ProcessPipeCall
