import Kernel.Proofs.AssemblyVisitInvariant
import Kernel.Proofs.AssemblyPollPhase

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open RunIngress.RxCopy (RingFrom RingTick)
open SlotModel.EgressRun.Filter (Template)
open SlotModel.Kill (Family)
open SlotModel.NanoTime.Sys (clockBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j n : Nat} {v : Fin 16} {P : Addr → Prop}

open DeferredTx (Retained)
open SlotModel.NetRun.Ready (PhaseEdge)
variable {T : Check} {V : Resume.Post}

theorem PhysicalEntry.filterInstalled
    (ent : PhysicalEntry VisitInvariant w e sig b j v)
    (up : ¬ Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b j))
    (fr : Frame SlotModel.NetRow.RxConfig (traceWith e sig b j).cpu.external x.cpu.external) :
    IngressFilter.Installed x.cpu.external (effectiveCfg pin w.deviceMac) := by
  obtain ⟨_,mac,cfg⟩ := ent.prior.2.online up
  exact SlotModel.NetRow.rxConfigInstalled (cfg (.inl ent.src.user.cpu.ready.slot.user.cpl)) mac fr

theorem AtCut.parkedOrigin (cut : AtCut VisitInvariant w e sig b k j x)
    (seen : ∃ i ≤ j, (traceWith e sig b i).cpu.CPL = 3) (parked : NoRunnable x) :
    ServiceOrigin w e sig b j x :=
  (cut.extra seen).idle parked

theorem ServiceOrigin.guardPlan (hb : Booted pin w e b) (cv : CoveredPrefix e sig b j)
    (origin : ServiceOrigin w e sig b j (traceWith e sig b j))
    (ledger : Ledger w e sig b j) (cal : Calibrated e sig b j (traceWith e sig b j))
    (held : Retained w (traceWith e sig b) (obsWith e sig b) j)
    (path : Resume.PlanCost e sig T n j (traceWith e sig b j) V)
    (check : ∀ {k a c obs}, Edge e sig k a c obs → T k a c obs →
      StrongTick w e sig b k a c obs ∧ RunService.GuardedCpu w e sig k a c obs)
    (effects : ∀ {k}, CoveredPrefix e sig b k →
      Span e sig T j (traceWith e sig b j) k (traceWith e sig b k) →
      Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      T k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      GuardedUpdate VisitInvariant w e sig b k) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n j (traceWith e sig b j) V := by
  let I : Resume.Post := fun k a => Span e sig T j (traceWith e sig b j) k a ∧
    Ledger w e sig b k ∧ Calibrated e sig b k a ∧ Retained w (traceWith e sig b) (obsWith e sig b) k
  have initial : I j (traceWith e sig b j) := ⟨.zero _ _,ledger,cal,held⟩
  refine (path.onTrace (Q := PhysicalTick VisitInvariant w e sig b) (H := I) rfl cv initial ?_).weaken
    (fun out => out.1)
  rintro k a c obs edge hit atK cov ⟨span,bal,time,old⟩
  obtain ⟨_,atC,atObs⟩ := edge.actual atK cov
  subst a c obs
  have facts := effects cov span edge hit
  obtain ⟨strong,cpu⟩ := check edge hit
  have prior := span.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ e s => (check e s).2
  obtain ⟨_,_,ctx⟩ := origin.interval hb prior
  obtain ⟨sent,service,retained⟩ := old.guarded hb ctx.toScheduled ctx.history ctx.ready ctx.debt edge cpu
  have guard := guardPassive hb bal cpu edge facts.site sent service
  have next := facts.clock time
  exact ⟨⟨cpu.priv,⟨strong,guard⟩,next.cut,facts.pid,
    fun prev => ⟨retained,facts.extra prev.2⟩⟩,span.snoc edge hit,bal.advance guard,next,retained⟩

theorem ServiceOrigin.leaves [ProtectsRows P] (hb : Booted pin w e b) (cv : CoveredPrefix e sig b j)
    (origin : ServiceOrigin w e sig b j (traceWith e sig b j))
    (ledger : Ledger w e sig b j) (cal : Calibrated e sig b j (traceWith e sig b j))
    (held : Retained w (traceWith e sig b) (obsWith e sig b) j)
    (path : Resume.PlanCost e sig (Leaf P w e sig) n j (traceWith e sig b j) V) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n j (traceWith e sig b j) V :=
  origin.guardPlan hb cv ledger cal held path (fun _ s => Leaf.checked hb.1 s)
    fun _ _ edge s => (Leaf.visitEffects hb edge s).update

end Kernel.Proofs.Direct.NetRun.DenialVisit
