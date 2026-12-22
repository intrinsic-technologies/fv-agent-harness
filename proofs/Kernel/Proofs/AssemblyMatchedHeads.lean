import Kernel.Proofs.AssemblyMatchedRoute

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k t : Nat} {V Z : Resume.Post} {o : StepObs}

theorem PhysicalEntry.matchedCut {v : Fin 16} (ent : PhysicalEntry H w e sig b k v)
    {l y} (path : Span e sig (MatchedTick H w e sig b) (k+1) (traceWith e sig b (k+1)) l y) :
    AtCut H w e sig b k l y := by
  have init : AtCut H w e sig b k (k+1) (traceWith e sig b (k+1)) :=
    ⟨ent.here.boot,Nat.le_succ _,rfl,ent.here.covered,ent.balance,ent.calibrated.cut,
      fun _ => ent.pid,ent.current.1,fun _ => ent.current.2⟩
  refine path.fold (AtCut H w e sig b k) init ?_
  intro t a c o cur edge tick
  obtain ⟨cov,atC,_⟩ := edge.actual cur.actual cur.covered
  have seen : ∃ j ≤ t, (traceWith e sig b j).cpu.CPL = 3 :=
    ⟨k,cur.order,ent.src.user.cpu.ready.slot.user.cpl⟩
  have moved := tick.carry ⟨cur.held,cur.extra seen⟩
  exact ⟨cur.boot,Nat.le.step cur.order,atC,cov,cur.balance.advance tick.guard,
    tick.clock,fun _ => tick.pid (cur.pid seen),moved.1,fun _ => moved.2⟩

theorem MatchedPlan.after (head : MatchedPlan H w e sig b Z t x)
    (next : ∀ {l y}, Z l y → MatchedPlan H w e sig b V l y) :
    MatchedPlan H w e sig b V t x := by
  obtain ⟨n,pos,path⟩ := head
  have tail : ∀ {l y}, Z l y → ∃ m, Resume.PlanCost e sig (MatchedTick H w e sig b) m l y V := by
    intro l y out
    obtain ⟨m,_,plan⟩ := next out
    exact ⟨m,plan⟩
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable path tail
  exact ⟨n+m,by omega,plan⟩

theorem MatchedTick.withBacking (h : MatchedTick H w e sig b k x y o)
    (edge : Edge e sig k x y o) : MatchedTick (WithBacking H) w e sig b k x y o := by
  refine ⟨h.priv,h.rest,h.paired,h.guard,h.clock,h.pid,?_⟩
  rintro ⟨held,old,back⟩
  have next := h.carry ⟨held,old⟩
  exact ⟨next.1,next.2,back.journal edge h.rest.2.replays⟩

theorem MatchedPlan.withBacking (h : MatchedPlan H w e sig b V k x) :
    MatchedPlan (WithBacking H) w e sig b V k x := by
  obtain ⟨n,pos,path⟩ := h
  exact ⟨n,pos,path.map fun _ _ _ _ edge step => step.withBacking edge⟩

theorem MatchedPlan.service (h : MatchedPlan VisitInvariant w e sig b V k x)
    (act : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (finish : ∀ {l y}, V l y → y.cpu.CPL = 3 → ServiceCut (traceWith e sig b) l) :
    MatchedPlan ServiceVisits w e sig b V k x := by
  obtain ⟨n,pos,path⟩ := h.withBacking
  let T : Check := fun j a c o =>
    MatchedTick (WithBacking VisitInvariant) w e sig b j a c o ∧ traceWith e sig b j = a
  have logged := path.onTrace (H := fun _ _ => True) (Q := T) act cov trivial
    (fun _ step atK _ _ => ⟨⟨step,atK⟩,trivial⟩)
  refine ⟨n,pos,(logged.mapTarget (Q := MatchedTick ServiceVisits w e sig b) ?_).weaken
    (fun out => out.1)⟩
  rintro j a c o _ ⟨tick,actual⟩ target
  refine ⟨tick.priv,tick.rest,tick.paired,tick.guard,tick.clock,tick.pid,?_⟩
  rintro ⟨held,old,_⟩
  have next := tick.carry ⟨held,old⟩
  refine ⟨next.1,next.2,?_⟩
  rintro (user | ⟨t,eq,user⟩)
  · rcases target with done | ⟨_,_,more,_⟩
    · exact finish done.1 user
    · rw [more.priv] at user
      contradiction
  · have same := Nat.succ.inj eq
    subst t
    rw [actual,tick.priv] at user
    contradiction

end Kernel.Proofs.Direct.NetRun.DenialVisit
