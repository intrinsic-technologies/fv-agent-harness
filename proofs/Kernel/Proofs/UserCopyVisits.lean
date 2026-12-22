import Kernel.Proofs.UserCopyPhysicalLive
import Kernel.Proofs.AssemblyMatchedRest

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open NetRun.DenialVisit
open RunGuardCold (ParkLocal)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def VisitPlan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k t : Nat) : Prop :=
  MatchedPlan VisitInvariant w e sig b (fun l y =>
    NetRun.DenialVisit.Arrived w e sig b k l y ∧ ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y)
    t (traceWith e sig b t)

structure VisitPlans : Prop where
  call : ∀ {w e sig b k i n ip}, PhysicalEntry LiveQueueVisits w e sig b k i →
    IssuedCall w e sig b k i n ip → VisitPlan w e sig b k (k+1)
  fault : ∀ {w e sig b k i}, PhysicalEntry LiveQueueVisits w e sig b k i →
    UserRun.AtTrap w sig (k+1) i (traceWith e sig b (k+1)) → VisitPlan w e sig b k (k+1)
  idle : ∀ {w e sig b k}, AtCut VisitInvariant w e sig b k k (traceWith e sig b k) →
    (traceWith e sig b k).cpu.CPL = 0 →
    queuePoll w e sig b k (traceWith e sig b k) → VisitPlan w e sig b k k

private def Point (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (t : Nat) : Prop :=
  (traceWith e sig b t).cpu.CPL = 3 ∨
    ((traceWith e sig b t).cpu.CPL = 0 ∧ queuePoll w e sig b t (traceWith e sig b t))

private def Progress (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (t k : Nat) : Prop :=
  Boundary e sig b k ∨ ∃ l, t < l ∧ l ≤ k ∧ Point w e sig b l

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k t j : Nat}

private theorem advancePlan (cov : CoveredPrefix e sig b (k+1)) (lo : t ≤ j) (hi : j ≤ k)
    (h : VisitPlan w e sig b t j) : Progress w e sig b t k := by
  obtain ⟨n,pos,path⟩ := h
  rcases path.until (show j ≤ k+1 by omega) with ⟨l,y,span,lower,_,⟨hit,_⟩,loc⟩ | ⟨y,span⟩
  · obtain ⟨_,atY,steps⟩ := span.traced (b₀ := b) rfl (cov.mono (by omega))
    subst y
    by_cases past : k < l
    · exact .inl (steps k hi past).2
    refine .inr ⟨l,by omega,by omega,?_⟩
    rcases hit with ⟨_,_,src⟩ | ⟨priv,_,poll⟩
    · exact .inl src.user.cpu.ready.slot.user.cpl
    exact .inr ⟨priv,poll,loc⟩
  obtain ⟨_,_,steps⟩ := span.traced (b₀ := b) rfl (cov.mono (by omega))
  exact .inl (steps k hi (Nat.lt_succ_self _)).2

private theorem advanceUser (plans : VisitPlans) (f : MatchedFamily)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b (k+1)) (lt : t < k)
    (user : (traceWith e sig b t).cpu.CPL = 3) : Progress w e sig b t k := by
  have pre := cov.mono (show t ≤ k+1 by omega)
  rcases (f.work.physical.user hb pre user).hit with ⟨p,v,src⟩ | ⟨priv,_,_⟩
  · have step : UserRun.Step w e sig b t (traceWith e sig b t) v :=
      (src.user.cpu.stepCases p src.user.system.tables).elim id
        ((src.decodeStack p).mpr (familyDecode p src))
    rcases step.outcome with gap | ⟨y,o,tr⟩
    · exact (cov t (by omega) gap).elim
    obtain ⟨cov1,atY,obs⟩ := tr.edge.actual p.atIndex p.covered
    subst y o
    have log := tr.userEdge p step.checked src.user.system.device.boundary
    rcases tr.route with (cpu | fault | ⟨_,_,issue⟩) | ⟨z,r,irq⟩
    · exact .inr ⟨t+1,Nat.lt_succ_self _,lt,.inl cpu.ready.slot.user.cpl⟩
    · have mid := hereNext p tr.edge log.run log.control (.trap src.user p.atIndex tr fault)
      exact advancePlan cov (Nat.le_succ t) lt (plans.fault (f.entry mid src log) fault)
    · have call := src.user.issuedAt p tr issue
      have mid := hereNext p tr.edge log.run log.control (.syscall src.user p.atIndex call)
      exact advancePlan cov (Nat.le_succ t) lt (plans.call (f.entry mid src log) call)
    · by_cases inside : k = t+1
      · subst k
        apply Or.inl
        apply Boundary.other rfl
        rw [irq.trip.delivery.rip]
        unfold NoEntry
        decide
      obtain ⟨_,atZ,obs2⟩ := irq.trip.leave.actual (b₀ := b) rfl cov1
      subst z r
      exact .inr ⟨t+2,by omega,by omega,.inl irq.post.slot.user.cpl⟩
  rw [priv] at user
  contradiction

private theorem advance (plans : VisitPlans) (f : MatchedFamily)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b (k+1))
    (priv : (traceWith e sig b k).cpu.CPL = 0) (le : t ≤ k)
    (seen : ∃ j ≤ t, (traceWith e sig b j).cpu.CPL = 3)
    (cur : Point w e sig b t) : Progress w e sig b t k := by
  rcases cur with user | ⟨ring,poll⟩
  · rcases Nat.lt_or_eq_of_le le with lt | rfl
    · exact advanceUser plans f hb cov lt user
    rw [priv] at user
    contradiction
  have pre := cov.mono (show t ≤ k+1 by omega)
  obtain ⟨d,lo,first⟩ := RunIngress.firstUserUpTo _ t seen
  have vis := f.work.physical
  obtain ⟨clock,pid⟩ := vis.controls hb first lo pre
  have prev := vis.cut hb pre seen
  have cut : AtCut VisitInvariant w e sig b t t (traceWith e sig b t) :=
    ⟨hb,Nat.le_refl _,rfl,pre,vis.balance hb first lo pre,
      clock,pid,prev.1,fun _ => prev.2.1.1.1⟩
  exact advancePlan cov (Nat.le_refl _) le (plans.idle cut ring poll)

theorem VisitPlans.coverage (plans : VisitPlans) (f : MatchedFamily) : Coverage := by
  intro w e sig b k hb cov seen priv
  obtain ⟨d,le,user⟩ := seen
  suffices ∀ n t, k ≤ t+n → d ≤ t → t ≤ k → Point w e sig b t → Boundary e sig b k from
    this k d (by omega) (Nat.le_refl _) le (.inl user)
  intro n
  induction n with
  | zero =>
    intro t bound lo hi pt
    rcases advance plans f hb cov priv hi ⟨d,lo,user⟩ pt with done | ⟨l,_,_,_⟩
    · exact done
    omega
  | succ n ih =>
    intro t bound lo hi pt
    rcases advance plans f hb cov priv hi ⟨d,lo,user⟩ pt with done | ⟨l,lt,upper,next⟩
    · exact done
    exact ih l (by omega) (by omega) upper next

end Kernel.Proofs.Direct.CopyGuard
