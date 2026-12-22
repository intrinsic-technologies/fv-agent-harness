import Kernel.Proofs.ProcessBoundary
import Kernel.Proofs.ProcessSwitchExit
import Kernel.Proofs.UserFaultQueueTrap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Execution (SignalSchedule)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits ServiceVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option backward.isDefEq.lazyWhnfCore true
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {i : Fin 16} {k j l n : Nat}

section
open Kernel.Proofs.Checked.Execution

omit [Kernel.Proofs.NetworkConfig] in
theorem byUser {P : Check} {R : Resume.Post}
    (plan : Resume.PlanCost e sig P n k x R)
    (kernel : ∀ {t a c o}, P t a c o → a.cpu.CPL = 0)
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ t c, k + n ≤ t ∧ t ≤ l ∧ Span e sig P k x t c ∧ traceWith e sig b t = c ∧ R t c := by
  have early {t c} (path : Span e sig P k x t c) : t ≤ l := by
    apply Nat.le_of_not_lt
    intro more
    have bad := kernel ((path.traced actual cov).2.2 l le more)
    rw [user] at bad
    contradiction
  rcases plan.until (Nat.le_succ_of_le le) with ⟨t,c,path,lo,_,out⟩ | ⟨c,path⟩
  · exact ⟨t,c,lo,early path,path,(path.traced actual cov).2.1,out⟩
  exact (Nat.not_succ_le_self _ (early path)).elim

theorem faultDead (fault : ProcessBoundary.Fault w e sig b j i)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ t, j < t ∧ t ≤ l ∧ ¬ Transport.live ProcessRun.lm (traceWith e sig b t) i := by
  obtain ⟨entry,trap⟩ := fault
  have src : PhysicalEntry ServiceVisits w e sig b j i :=
    ⟨entry.start,entry.src,entry.tr,entry.log,entry.here,entry.before,entry.balance,
      entry.calibrated,entry.pid,⟨entry.prior.1,entry.prior.2.1⟩,
      ⟨entry.current.1,entry.current.2.1⟩⟩
  have queue := (entry.prior.2.2 (.inl entry.src.user.cpu.ready.slot.user.cpl)).1
  obtain ⟨_,_,_,_,plan⟩ := RunGuardCold.PhysicalEntry.trapIngressQueue src trap queue
  obtain ⟨m,d,lo,hi,path,_,exit,pre,bound,prior,files,qD⟩ :=
    byUser plan (fun tick => tick.priv) rfl entry.here.covered lt user
  have cut := src.backedVisit.forgetBacking.cut path
  obtain ⟨_,_,reap⟩ := exit.decisionQueue src pre bound prior files cut qD
  obtain ⟨t,c,lo',hi',_,actual,out,_⟩ :=
    byUser reap (fun tick => tick.priv) cut.actual cut.covered hi user
  refine ⟨t,by omega,hi',?_⟩
  rw [actual]
  exact fun live => ((out.live i).mp live).1 rfl

end

open Kernel.Spec.Execution

theorem nextLive (boot : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (next : ProcessView.Next (traceWith e sig b) i j l) :
    ∀ t, j ≤ t → t ≤ l → Transport.live ProcessRun.lm
      (Checked.Execution.traceWith e sig b t) i := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  have old := cov.mono (Nat.le_of_lt next.order)
  have src := (ProcessBoundary.visit boot old next.start).2
  have dst := (ProcessBoundary.visit boot cov next.stop).2
  have landed := ProcessBoundary.family.work.physical.user boot (sim.covered.mp cov)
    dst.user.cpu.ready.slot.user.cpl
  have same := next.same
  unfold ProcessView.pid at same
  rw [sim.state cov,sim.state old] at same
  exact landed.pid.history.same j (Nat.le_of_lt next.order)
    src.user.cpu.ready.slot.user.cpl i (.inl src.user.runnable) (.inl dst.user.runnable)
    (congrArg UInt32.toNat same)

theorem initialLive (boot : Booted pin w e b) (first : FirstUser (traceWith e sig b) k)
    (cov : CoveredPrefix e sig b l) (user : ProcessView.User (traceWith e sig b) l i)
    (small : i.val < 3) :
    k ≤ l ∧ ∀ t, k ≤ t → t ≤ l → Transport.live ProcessRun.lm
      (Checked.Execution.traceWith e sig b t) i := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  have dst := (ProcessBoundary.visit boot cov user).2
  obtain ⟨_,start,le,seen,history⟩ :=
    (dst.user.system.roles.boot i (.inl dst.user.runnable) small).1
  have eq : start = k := by
    rcases Nat.lt_trichotomy start k with lt | same | gt
    · exact (first.2 start lt (by rw [sim.state (cov.mono le)]; exact seen.1)).elim
    · exact same
    exact (seen.2 k gt (by rw [← sim.state (cov.mono (by omega))]; exact first.1)).elim
  subst start
  exact ⟨le,fun t lo hi => (history t lo hi).1⟩

theorem resumeCases (boot : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (next : ProcessView.Next (traceWith e sig b) i j l) :
    ProcessView.Resume pin e sig b i j l ∨
      ProcessView.Call pin (traceWith e sig b) i j ∧ ProcessBoundary.Issue w e sig b j i := by
  rcases ProcessBoundary.classify boot (cov.mono next.order) next.start with
    call | ⟨_,fault | done⟩
  · exact .inr call
  · have dst := (ProcessBoundary.visit boot cov next.stop).2
    obtain ⟨t,lo,hi,dead⟩ := faultDead fault next.order dst.user.cpu.ready.slot.user.cpl
    exact (dead (nextLive boot cov next t (Nat.le_of_lt lo) hi)).elim
  exact .inl (done l next)

theorem exit (boot : Booted pin w e b) (_first : FirstUser (traceWith e sig b) k)
    (cov : CoveredPrefix e sig b (k+n)) :
    ∀ i j, k ≤ j → j < k+n → ProcessView.Call pin (traceWith e sig b) i j →
      ProcessView.nr (traceWith e sig b) j = 25 → ProcessView.Exit (traceWith e sig b) i j (k+n) := by
  intro i j _ lt call nr l order hi user
  have sim := ProcessBoundary.replay (sig := sig) boot
  obtain ⟨entry,_,_,issue⟩ := ProcessBoundary.issued boot (cov.mono lt) call
  have dst := (ProcessBoundary.visit boot (cov.mono hi) user).2
  have landed := ProcessBoundary.family.work.physical.user boot (sim.covered.mp (cov.mono hi))
    dst.user.cpu.ready.slot.user.cpl
  unfold ProcessView.nr at nr
  unfold ProcessView.pid
  rw [sim.state (cov.mono (Nat.le_of_lt lt))] at nr ⊢
  rw [sim.state (cov.mono hi)]
  exact exitDifferent boot entry.src issue nr order dst.user.cpu.ready.slot.user.cpl
    landed.pid (.inl dst.user.runnable)

end Kernel.Proofs.Direct.ProcessSwitch
