import Kernel.Proofs.ProcessForkReceipt
import Kernel.Proofs.FamilyForkQueueRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.SlotModel.ProcessRun.Family (ForkRunL)
open Kernel.Proofs.Direct.ProcessRun (RoleBytes)
open DeferredTx (Retained)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {j t : Nat} {p : Fin 16} {T : Check}

theorem forkPhysicalSpan (entry : PhysicalEntry VisitInvariant w e sig b j p)
    (path : Span e sig T (j+1) (traceWith e sig b (j+1)) t x)
    (check : ∀ {k a c obs}, Edge e sig k a c obs → T k a c obs →
      StrongTick w e sig b k a c obs ∧ RunService.GuardedCpu w e sig k a c obs)
    (effects : ∀ {k}, CoveredPrefix e sig b k →
      Span e sig T (j+1) (traceWith e sig b (j+1)) k (traceWith e sig b k) →
      Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      T k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      GuardedUpdate VisitInvariant w e sig b k) :
    Span e sig (PhysicalTick VisitInvariant w e sig b) (j+1) (traceWith e sig b (j+1)) t x := by
  have hb := entry.here.boot
  have cv := entry.here.covered
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨dev,reg⟩ := entry.src.user.system.device.covered hb chk cv entry.src.registered
  let I : Resume.Post := fun k a =>
    Span e sig (PhysicalTick VisitInvariant w e sig b) (j+1) (traceWith e sig b (j+1)) k a ∧
    Span e sig T (j+1) (traceWith e sig b (j+1)) k a ∧
    Ledger w e sig b k ∧ Calibrated e sig b k a ∧ Retained w (traceWith e sig b) (obsWith e sig b) k
  have initial : I (j+1) (traceWith e sig b (j+1)) :=
    ⟨.zero _ _,.zero _ _,entry.balance,entry.calibrated,entry.current.1⟩
  suffices I t x from this.1
  apply path.fold I initial
  rintro k a c obs ⟨physical,span,bal,time,old⟩ edge hit
  obtain ⟨cov,atK,_⟩ := span.traced rfl cv
  obtain ⟨_,atC,atObs⟩ := edge.actual atK cov
  subst a c obs
  have facts := effects cov span edge hit
  obtain ⟨strong,cpu⟩ := check edge hit
  have prior := span.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ e s => (check e s).2
  have ctx := dev.guardedInterval hb cv prior reg
  obtain ⟨sent,service,retained⟩ := old.guarded hb ctx.toScheduled ctx.history ctx.ready ctx.debt edge cpu
  have guard := guardPassive hb bal cpu edge facts.site sent service
  have next := facts.clock time
  exact ⟨physical.snoc edge ⟨cpu.priv,⟨strong,guard⟩,next.cut,facts.pid,
    fun prev => ⟨retained,facts.extra prev.2⟩⟩,span.snoc edge hit,bal.advance guard,next,retained⟩

theorem forkPrefixPhysical (entry : PhysicalEntry VisitInvariant w e sig b j p)
    (path : Span e sig (ForkRunL w e sig b p) (j+1) (traceWith e sig b (j+1)) t x) :
    Span e sig (PhysicalTick VisitInvariant w e sig b) (j+1) (traceWith e sig b (j+1)) t x ∧
    ∀ u, j ≤ u → u < t →
      Frame RoleBytes (traceWith e sig b u).cpu.external (traceWith e sig b (u+1)).cpu.external := by
  have hb := entry.here.boot
  have he := hb.2.1
  have db : DebugProtection w e sig b := fun act d en pre =>
    NetRun.debugDeliveryProtected hb act d en pre
  refine ⟨forkPhysicalSpan entry path (fun edge h => ForkRunL.checked he hb.1 edge h)
    (fun _ _ edge h => (ForkRunL.effects he hb db edge h).update),?_⟩
  intro u lo hi
  rcases Nat.eq_or_lt_of_le lo with rfl | lt
  · apply entry.log.frame.mono
    rintro q ⟨v,h⟩
    left
    change 0x200000 ≤ q.toNat ∧ q.toNat < 0x1200000
    unfold Window at h
    omega
  have both := path.map (Q := fun k a c o => Edge e sig k a c o ∧ ForkRunL w e sig b p k a c o)
    fun _ _ _ _ edge h => ⟨edge,h⟩
  obtain ⟨edge,hit⟩ := (both.traced rfl entry.here.covered).2.2 u lt hi
  exact (ForkRunL.effects he hb db edge hit).roles

end Kernel.Proofs.Direct.NetRun.DenialVisit
