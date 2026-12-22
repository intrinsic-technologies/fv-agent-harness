import Kernel.Proofs.FamilyWait4SlotWhole
import Kernel.Proofs.SysTransitionSlotEdgeGuard
import Kernel.Proofs.AssemblyVisitSeek
import Kernel.Proofs.FamilyWait4Physical
import Kernel.Proofs.SysTransitionSlotReplayPath

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open ProcessRun (lm FieldEq role_eq extend_boot)
open SlotModel.SysTransition (CodeCheck WithRx WaitKcP WaitParkTickP SlotEdge ParkPaired
  frameR PassiveR waitRaw waitRoles physUpdate slotStores_nic edgeAccess spanBacked current_load)
open SlotModel.UserCopy.Bulk (slotStores)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c h : PlatformState} {j l k n nr : Nat} {i : Fin 16} {C : Prop} {o : StepObs}
  {V : Resume.Post}

structure BodyTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (C : Prop) (i : Fin 16) (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  raw : CodeCheck (fun _ => False) (slotStores true i) w e sig (WithRx (WaitKcP C e sig)) k a c o
  paired : ParkPaired w e sig b k a c o
  slot : SlotEdge (i ≠ 0) (fun _ => False) (slotStores true i) w e sig k a c o

theorem BodyTick.checked (hit : BodyTick w e sig b C i k a c o) : WaitParkTickP w e sig b C i k a c o :=
  ⟨hit.raw,hit.paired.1.tick,hit.paired.2⟩

theorem BodyTick.state (hit : BodyTick w e sig b C i k a c o) (hw : valid w)
    (live : Transport.live lm a 0) : FieldEq a c 0 lm.procStateOff := by
  have chk := hit.raw
  rcases chk.1.2.1 with tame | ⟨r,f⟩
  · have fr : Frame ProcessRun.RoleBytes a.cpu.external c.cpu.external :=
      SlotModel.SysTransition.CodeCheck.roles hw ⟨⟨chk.1.1,⟨tame.1,chk.1.2.2⟩⟩,chk.2⟩
    exact role_eq fr 0 (by decide) (by decide)
  rcases f.2.1 with ⟨zombie,store⟩ | ⟨_,store⟩
  · have ne : r ≠ 0 := by
      rintro rfl
      exact SlotModel.SysTransition.live_state live zombie
    exact store.apart (by decide) (by decide) (by decide) (.inl ne)
  exact store.apart (by decide) (by decide) (by decide) (.inr (.inr (by decide)))

theorem BodyTick.request (hw : valid w)
    (req : Transport.request lm pin (traceWith e sig b) j k nr)
    (hit : BodyTick w e sig b C i k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    Transport.request lm pin (traceWith e sig b) j (k+1) nr := by
  obtain ⟨lt,entered,service,num,prior⟩ := req
  refine ⟨Nat.lt_succ_of_lt lt,entered,service,num,?_⟩
  intro t lo hi
  rcases Nat.eq_or_lt_of_le hi with rfl | old
  · have svc := (prior k lt (Nat.le_refl _)).2
    have live : Transport.live lm (traceWith e sig b k) 0 := by
      obtain ⟨_,_,le,_,history⟩ := svc.1
      exact (history k le (Nat.le_refl k)).1
    have now : Transport.live lm (traceWith e sig b (k+1)) 0 := by
      have state := hit.state hw live
      unfold FieldEq ProcessRun.field at state
      unfold Transport.live
      rw [state]
      exact live
    have same := (hit.paired.1.tick.2.2.1 0 now).resolve_right fun h =>
      (by decide : ¬ (3 ≤ (0 : Fin 16).val)) h.1
    have chk := waitRaw hit.raw
    have step := (CodeCheck.control chk).1
    have fr := frameR hw step (fun p v mem hp =>
      (CodeCheck.check chk).1.1 p v mem (PassiveR.keepR hp))
    refine ⟨step.priv.2,extend_boot svc.1 now same.2,?_,?_⟩
    · unfold Transport.active
      rw [step.root]
      exact svc.2.1
    · refine Eq.trans ?_ svc.2.2
      apply UInt32.toBitVec_inj.mp
      rw [← current_load,← current_load]
      exact fr.load ⟨by decide,by decide,fun _ low high => .inl ⟨low,high⟩⟩
  exact prior t lo (Nat.le_of_lt_succ old)

theorem requestThrough (hw : valid w) (cv : CoveredPrefix e sig b l)
    (req : Transport.request lm pin (traceWith e sig b) j l nr)
    (path : Span e sig (BodyTick w e sig b C i) l (traceWith e sig b l) k (traceWith e sig b k)) :
    Transport.request lm pin (traceWith e sig b) j k nr := by
  let I := fun t x => CoveredPrefix e sig b t ∧ traceWith e sig b t = x ∧
    Transport.request lm pin (traceWith e sig b) j t nr
  suffices h : I k (traceWith e sig b k) from h.2.2
  refine path.fold I ⟨cv,rfl,req⟩ ?_
  rintro t x y o ⟨cov,atT,prev⟩ edge hit
  obtain ⟨next,atC,atO⟩ := edge.actual atT cov
  subst x y o
  exact ⟨next,rfl,hit.request hw prev⟩

theorem bodyPhysical (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (cut : AtCut VisitInvariant w e sig b j l h)
    (dev : Assembly.Device w e sig b l h) (reg : RunService.Registration e sig b l h)
    (req : i = 0 → Transport.request lm pin (traceWith e sig b) j l nr)
    (back : UserRun.TrapBacked h.cpu.external)
    (path : Resume.PlanCost e sig (BodyTick w e sig b C i) n l h V) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n l h V := by
  have hb := cut.boot
  have actual := cut.actual
  subst h
  have vi := cut.extra ⟨j,cut.order,entry.src.user.cpu.ready.slot.user.cpl⟩
  refine guardedUpdatePlan hb cut.covered dev reg cut.balance vi.calibrated cut.held path
    (fun _ hit => ⟨hit.checked.2.strong,hit.paired.1.tick.2.2.2.2.1⟩) ?_
  intro t _ span edge hit
  refine physUpdate hb edge (waitRaw hit.raw) hit.paired.1.tick (slotStores_nic hb.1) ?_
    (waitRoles hb edge hit.checked)
  by_cases zero : i = 0
  · exact .request (requestThrough hb.1 cut.covered (req zero) span)
  have present := spanBacked (fun h => (CodeCheck.control h.raw).1) span back
  exact edgeAccess (CodeCheck.control hit.raw).1.priv.1
    (SlotEdge.protected hb rfl edge hit.slot zero present)

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait
