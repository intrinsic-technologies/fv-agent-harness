import Kernel.Proofs.RunGuardPhysicalReturnFiltered
import Kernel.Proofs.RunGuardPhysicalReapCarry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (AtCut VisitInvariant DormantFds PhysicalTick guardedUpdatePlan)
open SlotModel.EgressRun.Filter (Template)
open Registry.PC.ReturnJournal (Extra)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

structure RankedVisitInputs (x : PlatformState) : Prop where
  dormant : DormantFds x.cpu.external
  template : ¬ Tx.nicOffline KernelLinkMap.pinned x → Template x.cpu.external

structure RankedKnown (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (x y : PlatformState) (o : StepObs) : Prop where
  tick : RankedTick w e sig k x y o
  occupied : ZombieBefore e sig k x y
  ready : RankedLast w e sig k x y o → RankedVisitInputs x

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y : PlatformState} {start j k n : Nat} {i : Fin 16} {f : Addr}
  {o : StepObs} {V : Resume.Post} {P : Check}

theorem RankedVisitInputs.after (r : RankedVisitInputs x) (p : ParkEndpoint x y) :
    RankedVisitInputs y :=
  ⟨p.dormant r.dormant,p.template r.template⟩

theorem RankedKnown.kernel (tick : RankedTick w e sig k x y o)
    (occupied : ZombieBefore e sig k x y) (priv : y.cpu.CPL = 0) :
    RankedKnown w e sig k x y o := by
  refine ⟨tick,occupied,?_⟩
  intro last
  cases last with
  | saved _ user | fresh _ user =>
    rw [priv] at user
    contradiction

theorem RankedKnown.update (cut : AtCut VisitInvariant w e sig b start j a)
    (dev : Assembly.Device w e sig b j a) (reg : RunService.Registration e sig b j a)
    (path : Span e sig (RankedTick w e sig) j a k (traceWith e sig b k))
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (step : RankedKnown w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (h : VisitInvariant w e sig b k (traceWith e sig b k)) :
    VisitInvariant w e sig b (k+1) (traceWith e sig b (k+1)) := by
  have hb := cut.boot
  obtain ⟨strong,cpu⟩ := step.tick.checks (b := b) hb.1 hb.2.1 edge
  have fr := step.tick.frame hb.1
  have clock := fr.accounts.mono (Q := SlotModel.NanoTime.Sys.clockBytes) fun _ hp => .inr (.inl hp)
  rcases step.tick.classify with kernel | last
  · refine VisitInvariant.afterRoles hb edge cpu strong.1.2 kernel
      (step.tick.family hb.1 step.occupied) (fun _ => .inr ?_) clock h
    exact ⟨j,a,dev,reg,cut.covered,path.map fun _ _ _ _ e' s => (s.checks (b := b) hb.1 hb.2.1 e').2⟩
  have r := step.ready last
  have keep := last.transfer hb rfl edge
  refine ⟨h.calibrated.frame (Nat.le_succ _) clock,keep.family h.family,?_,
    fun _ => keep.dormant r.dormant,?_⟩
  · intro _
    exact ⟨j,a,dev,reg,cut.covered,(path.snoc edge step.tick).map
      fun _ _ _ _ e' s => (s.checks (b := b) hb.1 hb.2.1 e').2⟩
  intro up
  obtain ⟨ring,mac,_⟩ := h.posted (keep.online up)
  refine ⟨ring.next (o := _) ⟨edge,.inl (cpu.cpu.preserves cpu.empty cpu.register)⟩,?_,
    fun _ => (r.template (keep.online up)).frame keep.filter⟩
  rcases strong.1.2 with ⟨s,_⟩ | s
  · exact (mac.step hb.1 s.cpu s.protect s.skip.bytes).2
  · exact (mac.step hb.1 s.cpu s.protect s.untouched).2

theorem RankedKnown.plan (cut : AtCut VisitInvariant w e sig b start j a)
    (seen : ∃ t ≤ j, (traceWith e sig b t).cpu.CPL = 3)
    (dev : Assembly.Device w e sig b j a) (reg : RunService.Registration e sig b j a)
    (roles : ProcessRun.Roles (traceWith e sig b) j)
    (path : Resume.PlanCost e sig (RankedKnown w e sig) n j a V) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n j a V := by
  have act := cut.actual
  subst a
  have hb := cut.boot
  refine guardedUpdatePlan hb cut.covered dev reg cut.balance (cut.extra seen).calibrated
    cut.held path (fun edge step => step.tick.checks hb.1 hb.2.1 edge) ?_
  intro t cov history edge step
  have priorSpan := history.map (Q := RankedTick w e sig) fun _ _ _ _ _ s => s.tick
  have fr := step.tick.frame hb.1
  exact ⟨step.tick.site hb edge,
    fun cal => cal.frame (Nat.le_succ t) (fr.accounts.mono fun _ hp => .inr (.inl hp)),
    fr.pid (rankedRoles priorSpan hb.1 rfl cut.covered roles) (step.occupied.parents rfl rfl cov),
    step.update cut dev reg priorSpan edge⟩

theorem RankedKnown.ofReturn (hb : Booted pin w e b) (actual : traceWith e sig b j = a)
    (ready : RankedVisitInputs a) (path : Resume.PlanCost e sig P n j a V)
    (check : ∀ {t u v obs}, P t u v obs →
      RankedTick w e sig t u v obs ∧ Frame (ReturnLog.Bytes Extra) u.cpu.external v.cpu.external) :
    Resume.PlanCost e sig (RankedKnown w e sig) n j a V := by
  have dma := (DmaRun.config hb sig j).1
  change (raiseSignal (sig j) (traceWith e sig b j)).nic.cfg.dma = c6iMetalLayout.nicDma at dma
  rw [(raised_fields _ _).1,actual] at dma
  refine (path.mapState (Q := RankedKnown w e sig) (H := Span e sig P j a)
    (.zero _ _) ?_).weaken (fun h => h.1)
  intro t u v obs edge s priorSpan
  have keep : ParkEndpoint a u :=
    .ofReturn (priorSpan.map fun _ _ _ _ e' p =>
      ((check p).1.checks (b := b) hb.1 hb.2.1 e').2) dma
      (priorSpan.fold (fun _ z => Frame (ReturnLog.Bytes Extra) a.cpu.external z.cpu.external)
        (.refl _) fun _ _ _ _ prev _ p => prev.trans (check p).2)
  exact ⟨⟨(check s).1,.ofRoles ((check s).2.mono fun _ hp => .inl (.inl hp)),
    fun _ => ready.after keep⟩,priorSpan.snoc edge s⟩

theorem ReturnLog.savedKnown (hb : Booted pin w e b) (actual : traceWith e sig b j = a)
    (ready : RankedVisitInputs a) (path : Resume.PlanCost e sig (Saved Extra w e sig i f) n j a V) :
    Resume.PlanCost e sig (RankedKnown w e sig) n j a V :=
  RankedKnown.ofReturn hb actual ready path fun step => ⟨.saved step.narrow,step.keeps hb.1⟩

theorem ReturnLog.freshKnown (hb : Booted pin w e b) (actual : traceWith e sig b j = a)
    (ready : RankedVisitInputs a) (path : Resume.PlanCost e sig (Fresh Extra w e sig) n j a V) :
    Resume.PlanCost e sig (RankedKnown w e sig) n j a V :=
  RankedKnown.ofReturn hb actual ready path fun step => ⟨.fresh step.narrow,step.keeps hb.1⟩

end Kernel.Proofs.Direct.RunGuardCold
