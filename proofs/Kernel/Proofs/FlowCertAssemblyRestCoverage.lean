import Kernel.Proofs.FlowCertAssemblyRestCases
import Kernel.Proofs.FlowCertAssemblyReenter
import Kernel.Proofs.NicAdminMacNmi
import Kernel.Proofs.RunNmiPlan
import Kernel.Proofs.RunGuardCost

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open BootPair (VisitAt)
open RunGuardCold (adminPath)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def RestEdge (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := fun k x y o =>
  (∃ i, x.cpu.CPL = 3 ∧ UserRun.Checked w e sig b k x i) ∨ CheckedRest w e sig b k x y o

variable {poll : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k d : Nat} {i : Fin 16} {o : StepObs}

theorem RestCostedCases.afterUser (h : RestCostedCases poll)
    (p : Here w e sig b k x) (src : LaterUser w e sig b k x i)
    (chk : UserRun.Checked w e sig b k x i) (tr : UserRun.Transition w e sig b k x i y o) :
    VisitAt w e sig b (poll w e sig b) (k+1) y ∨
      RestCosted w e sig b (VisitAt w e sig b (poll w e sig b)) (k+1) y := by
  have log := tr.userEdge p chk src.user.system.device.boundary
  rcases tr.route with (cpu | fault | ⟨_,_,issue⟩) | ⟨_,_,irq⟩
  · obtain ⟨dev,reg⟩ := src.user.system.device.transition p.boot tr src.registered
    have user := src.user.nextAt p tr chk cpu dev
    have next := hereNext p tr.edge log.run log.control (.user user)
    exact .inl (.inl ⟨next,i,src.through (.snoc (.zero _ _) tr.edge log) user reg⟩)
  · have mid := hereNext p tr.edge log.run log.control (.trap src.user p.atIndex tr fault)
    exact .inr (h.fault mid src p.atIndex tr log fault)
  · obtain ⟨_,atY,obs⟩ := tr.edge.actual p.atIndex p.covered
    subst y o
    have call := src.user.issuedAt p tr issue
    have mid := hereNext p tr.edge log.run log.control (.syscall src.user p.atIndex call)
    obtain rfl := p.atIndex
    by_cases hit : FreshGetpid i (traceWith e sig b k)
    · obtain ⟨nr,_,_,peer⟩ := hit
      obtain ⟨cost,size,plan⟩ := src.reenterReplay mid log call nr peer
      refine .inr ⟨cost,by omega,(plan.map (Q := CheckedRest w e sig b)
        (fun _ _ _ _ _ step => CheckedRest.ofQuiet step)).weaken ?_⟩
      rintro l z ⟨_,_,_,_,_,here,next,_⟩
      exact .inl ⟨here,_,next⟩
    exact .inr (h.syscall mid src log call hit)
  · have mid := (src.user.firstNmi p irq).2.2
    obtain ⟨user,reg,_⟩ := irq.resumeRegistered mid src.user p.atIndex src.registered
    have atK := UserRun.at_prefix p
    refine .inr ⟨1,by decide,RunNmi.handlerPlan irq.trip irq.pending ?_ ?_⟩
    · exact ⟨⟨irq.iretTick b,KeyHandoff.nmi_user_leave irq
        (atK.cfg.symm ▸ (Direct.entry atK.boot).dma)
        (atK.cfg.symm ▸ (Direct.entry atK.boot).bar)⟩,.inl (NicAdmin.Mac.nmiReturn irq)⟩
    exact .inl ⟨irq.resumedHere mid user,i,
      src.through (irq.userSpan mid src.user p.atIndex) user reg⟩

theorem RestCostedCases.visit (h : RestCostedCases poll)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b (k+1))
    (hit : VisitAt w e sig b (poll w e sig b) k (traceWith e sig b k)) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (RestEdge w e sig b) n k (traceWith e sig b k)
      (VisitAt w e sig b (poll w e sig b)) := by
  rcases hit with ⟨p,slot,src⟩ | ⟨priv,pc,cur⟩
  · rcases ((h.costed.visits hb).atUser p src).2 with gap | ⟨z,r,edge,_⟩
    · exact (cov k (Nat.lt_succ_self _) gap).elim
    have step : UserRun.Step w e sig b k (traceWith e sig b k) slot :=
      (src.user.cpu.stepCases p src.user.system.tables).elim id (h.decode p src)
    have tr := step.retired edge
    have check : RestEdge w e sig b k (traceWith e sig b k) z r :=
      .inl ⟨slot,src.user.cpu.ready.slot.user.cpl,step.checked⟩
    have one := RunGuardCold.Cost.PausedTo.retire (gate := fun _ _ => False)
      (cur := fun _ _ => True) .here (fun f => f) edge check tr.carries
    rcases h.afterUser p src step.checked tr with now | ⟨n,_,plan⟩
    · refine ⟨1,by decide,one.weaken ?_⟩
      rintro _ _ ⟨rfl,rfl⟩
      exact now
    refine ⟨1+n,by omega,one.bind (m := n) ?_⟩
    rintro _ _ ⟨rfl,rfl⟩
    exact plan.map fun _ _ _ _ _ s => .inr s
  obtain ⟨n,pos,plan⟩ := h.idle hb (cov.mono (Nat.le_succ _)) priv pc cur
  exact ⟨n,pos,plan.map fun _ _ _ _ _ s => .inr s⟩

theorem RestCostedCases.prefix (h : RestCostedCases poll)
    (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d) :
    Resume.PrefixPlan e sig (RestEdge w e sig b) d (traceWith e sig b d)
      (fun k _ => ¬ CoveredPrefix e sig b (k+1)) := by
  have start := adminStartup hb (adminPath hb sig)
  obtain ⟨here,chosen,_⟩ := fromStartup hb start.toPrefix first
  let inv : Resume.Post := fun k x =>
    traceWith e sig b k = x ∧ VisitAt w e sig b (poll w e sig b) k x
  refine Resume.PrefixPlan.loop inv ⟨rfl,.inl ⟨here,0,afterFirst chosen hb⟩⟩ ?_
  rintro k x ⟨eq,hit⟩
  subst x
  by_cases cov : CoveredPrefix e sig b (k+1)
  · obtain ⟨n,pos,plan⟩ := h.visit hb cov hit
    apply plan.history.toPrefix.weaken
    rintro j c ⟨path,bound,next⟩
    have actual := (path.traced (b₀ := b) rfl (cov.mono (Nat.le_succ k))).2.1
    exact .inr ⟨by omega,actual,next⟩
  exact .here (.inl cov)

theorem RestCostedCases.coverage (h : RestCostedCases poll) : RestCoverage := by
  intro w e sig b d t hb first lo cov
  obtain ⟨_,_,steps⟩ := (h.prefix hb first).traceThrough (b₀ := b) (k := t+1) rfl
    (cov.mono (by omega)) (by omega) (fun j _ hi _ gap => gap (cov.mono hi))
  exact (steps t lo (Nat.lt_succ_self _)).2.imp_right fun hit => hit.2

end Kernel.Proofs.Direct.Assembly.Slice
