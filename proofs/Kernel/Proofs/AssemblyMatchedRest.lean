import Kernel.Proofs.AssemblyMatchedFamily

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open RunGuardCold (ParkLocal)
open SlotModel.SysTransition (IssuedCall)
open BootPair (VisitAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k d t : Nat} {poll H : Invariant}

theorem MatchedCases.controls (h : MatchedCases poll H) (hb : Booted pin w e b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d) (lo : d ≤ k) (cov : CoveredPrefix e sig b k) :
    ClockCut e sig b k (traceWith e sig b k) ∧ PidCut (traceWith e sig b) k := by
  obtain ⟨_,path,_⟩ := (h.visits hb first).traceThrough (b₀ := b) rfl first.covered lo
    (fun _ _ lt _ gap => gap (cov.mono lt))
  have init : Landing w e sig b poll d := .first hb first
  constructor
  · exact path.fold (ClockCut e sig b) init.clock
      (fun _ _ _ _ _ _ edge => edge.elim fun _ st => st.clock)
  intro _
  exact path.fold (fun t _ => PidRun (traceWith e sig b) t) init.pid
    (fun _ _ _ _ old _ edge => edge.elim fun _ st => st.pid old)

theorem MatchedFamily.entry (f : MatchedFamily) {i : Fin 16}
    (mid : Here w e sig b (k+1) (traceWith e sig b (k+1)))
    (src : LaterUser w e sig b k (traceWith e sig b k) i)
    (log : UserRun.UserEdge w e sig b i k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    PhysicalEntry LiveQueueVisits w e sig b k i := by
  have visits := f.work.physical
  have cpl := src.user.cpu.ready.slot.user.cpl
  have seen : ∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3 := ⟨k,Nat.le_refl _,cpl⟩
  have covered := mid.covered.mono (Nat.le_succ k)
  have land := visits.user mid.boot covered cpl
  have prior := visits.cut mid.boot covered seen
  rcases land.hit with ⟨p,_,_⟩ | ⟨priv,_,_⟩
  · have step : UserRun.Step w e sig b k (traceWith e sig b k) i :=
      (src.user.cpu.stepCases p src.user.system.tables).elim id
        ((src.decodeStack p).mpr (familyDecode p src))
    rcases step.outcome with gap | ⟨y,o,tr⟩
    · exact (mid.covered k (Nat.lt_succ_self _) gap).elim
    obtain ⟨_,atY,obs⟩ := tr.edge.actual p.atIndex p.covered
    subst y o
    have tick := PhysicalStep.user p src.user tr.edge log land.ledger land.clock prior.1
      (LiveReplay.Checked.Kernel.Proofs.Direct.RunGuardCold.queueVisitsStart.user p src tr log)
    exact ⟨p,src,tr,log,mid,land.ledger,tick.1.ledger land.ledger,
      (land.clock (.inl cpl) seen).user log,tick.1.pid land.pid,prior,tick.2 prior⟩
  · rw [priv] at cpl
    contradiction

theorem MatchedPlan.restLanding
    (seen : ∃ j ≤ t, (traceWith e sig b j).cpu.CPL = 3)
    (h : MatchedPlan VisitInvariant w e sig b (fun l y =>
      Arrived w e sig b k l y ∧ ParkLocal (traceWith e sig b) l y ∧ LiveQueueCut e sig b l y) t (traceWith e sig b t)) :
    RestCosted w e sig b (VisitAt w e sig b (seenLiveQueuePoll w e sig b)) t (traceWith e sig b t) := by
  obtain ⟨n,pos,path⟩ := h
  apply RestCosted.ofPlan path pos (fun _ _ _ _ _ s => s.rest)
  rintro j y _ bound ⟨⟨hit,_⟩,park⟩
  rcases hit with user | ⟨priv,pc,poll⟩
  · exact .inl user
  obtain ⟨r,lo,cpl⟩ := seen
  exact .inr ⟨priv,pc,⟨poll,park⟩,r,by omega,cpl⟩

theorem MatchedFamily.restIdle (f : MatchedFamily)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (priv : (traceWith e sig b k).cpu.CPL = 0)
    (poll : seenLiveQueuePoll w e sig b k (traceWith e sig b k)) :
    RestCosted w e sig b (VisitAt w e sig b (seenLiveQueuePoll w e sig b)) k (traceWith e sig b k) := by
  obtain ⟨⟨p,prior,queue⟩,seen⟩ := poll
  obtain ⟨d,lo,first⟩ := RunIngress.firstUserUpTo _ k seen
  have vis := f.work.physical
  obtain ⟨clock,pid⟩ := vis.controls hb first lo cov
  have prev := vis.cut hb cov seen
  have cur : AtCut VisitInvariant w e sig b k k (traceWith e sig b k) :=
    ⟨hb,Nat.le_refl _,rfl,cov,vis.balance hb first lo cov,
      clock,pid,prev.1,fun _ => prev.2.1.1.1⟩
  apply MatchedPlan.restLanding (k := k) seen
  apply PhysicalPlan.matched
  rcases p with (empty | rejected) | wait
  · obtain ⟨n,pos,path⟩ := LiveReplay.Checked.Kernel.Proofs.Direct.RunGuardCold.emptyIdleQueue cur prior empty queue
    refine ⟨n,pos,path.weaken ?_⟩
    rintro l y ⟨⟨still,ret,again⟩,loc⟩
    exact ⟨⟨.inr ⟨still.ctx.ready.core.priv,again.pc,.inl (.inl ⟨still,ret,again⟩)⟩,
      Transfer.ofParked priv (fun v => (empty.1.empty v).2)⟩,loc⟩
  · obtain ⟨n,pos,path⟩ := LiveReplay.Checked.Kernel.Proofs.Direct.RunGuardCold.rejectedIdleQueue cur prior rejected queue
    refine ⟨n,pos,path.weaken ?_⟩
    rintro l y ⟨still,loc⟩
    exact ⟨⟨.inr ⟨still.1.ready.core.priv,still.2.pc,.inl (.inr still)⟩,
      Transfer.ofParked priv (fun v => (rejected.1.empty v).2)⟩,loc⟩
  have path := LiveReplay.Checked.Kernel.Proofs.Direct.RunGuardCold.waitingIdleQueue cur prior wait queue
  obtain ⟨_,_,state⟩ := wait
  exact LiveReplay.Checked.Kernel.Proofs.Direct.RunGuardCold.finishScanQueue (fun span => cur.advanceSeen state.seen span) path

theorem MatchedFamily.rest (f : MatchedFamily) : RestCostedCases seenLiveQueuePoll := by
  refine ⟨?_,?_,?_,?_⟩
  · intro w e sig b k x i p src
    exact (src.decodeStack p).mpr (familyDecode p src)
  · intro w e sig b k i n ip mid src log call _
    exact MatchedPlan.restLanding ⟨k,Nat.le_succ _,src.user.cpu.ready.slot.user.cpl⟩
      (f.call (f.entry mid src log) call)
  · intro w e sig b k x i y o mid src eq tr log trap
    subst x
    obtain ⟨_,atY,atO⟩ := tr.edge.actual (b₀ := b) rfl (mid.covered.mono (Nat.le_succ k))
    subst y o
    exact MatchedPlan.restLanding ⟨k,Nat.le_succ _,src.user.cpu.ready.slot.user.cpl⟩
      (matchedFault (f.entry mid src log) trap)
  · intro w e sig b k hb cov priv _ poll
    exact f.restIdle hb cov priv poll

end Kernel.Proofs.Direct.NetRun.DenialVisit
