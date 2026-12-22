import Kernel.Proofs.UserCopyFreshEntry
import Kernel.Proofs.UserCopyFsReply
import Kernel.Proofs.UserCopyPhysicalLift
import Kernel.Proofs.VisitGetcwdQueue
import Kernel.Proofs.VisitFstatQueue
import Kernel.Proofs.VisitStatQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard.Stat
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (VisitInvariant QueueCut ServiceVisits transferHeld Transfer GuardedUpdate)
open RunGuardCold.Fresh
open SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open SlotModel.FsRun.FamilyFiles.FstatVisit (EndF)
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j n : Nat} {ip : Addr} {P : Check}

theorem complete (original : NetRun.DenialVisit.PhysicalEntry ServiceVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (queue : QueueCut e sig b j (traceWith e sig b j))
    (low : (regRax (traceWith e sig b j).cpu).toNat < 34)
    (reply : ∀ {t u v o}, NetRun.DenialVisit.Leaf HistKept w e sig t u v o → P t u v o)
    (check : ∀ {t u v o}, P t u v o →
      Assembly.Slice.StrongTick w e sig b t u v o ∧ RunService.GuardedCpu w e sig t u v o)
    (effects : ∀ {l t}, CoveredPrefix e sig b l →
      (i = 0 → Transport.request FsRun.lm pin (traceWith e sig b) j l
        (regRax (traceWith e sig b j).cpu).toNat) →
      Span e sig P l (traceWith e sig b l) t (traceWith e sig b t) →
      Edge e sig t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t) →
      P t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t) →
      GuardedUpdate VisitInvariant w e sig b t)
    (path : ∀ {k a l h x y},
      Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i →
      Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a →
      AtDispatchEntry w e sig b j i ip k a →
      Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h →
      SlotModel.Ready w e h → SlotModel.KernelState h → SlotModel.Kept a h →
      restricted w h.cpu.external → SlotModel.SysTransition.Fresh i (view a) y →
      SlotModel.SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae x →
      Matches x (view h) →
      ∃ m, Resume.PlanCost e sig (WithSite e sig i P) m l h (EndF w e sig b l h)) :
    PhysicalPlan VisitInvariant w e sig b (fun l y => Assembly.Slice.AnswerStop w e sig b j i l y ∧
      Transfer (traceWith e sig b) j l ∧ RunGuardCold.ParkLocal (traceWith e sig b) l y ∧
      QueueCut e sig b l y) (j+1) (traceWith e sig b (j+1)) := by
  have entry := original.backedVisit.forgetBacking
  let cost := Dispatch.freshCost (regRax (traceWith e sig b j).cpu).toNat
  have pos : 0 < cost := by unfold cost Dispatch.freshCost; omega
  obtain ⟨c0,head⟩ := entryPlan entry call (cost := cost) ⟨low,rfl⟩
  refine PhysicalPlan.after ⟨c0+cost,by omega,head.history⟩ ?_
  rintro l h ⟨whole,long,active,req,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
  have span := whole.map (Q := NetRun.DenialVisit.PhysicalTick VisitInvariant w e sig b)
    fun _ _ _ _ _ s => s.1
  have cut := entry.cut span
  obtain ⟨m,run⟩ := path entry.src pre ent hist rd kc kp hm fresh hd mt
  have body := onTrace run cut.actual cut.covered active (fun hit => (check hit).1.1.1.1.kernel)
  obtain ⟨dev,reg⟩ := VisitRead.handlerDevice entry call pre ent hist fresh hd mt
  have front := VisitWrite.dispatchFilter ent fresh hd mt
  have seen := entry.src.user.cpu.ready.slot.user.cpl
  have chk := (entry.log.user seen).1
  have suffix : Resume.PlanCost e sig (WithBoundary e sig b P) (m+14) l h (fun t d =>
      ∃ r, Pick w e sig b j n i ip r (c0+cost+m) t d ∧ Assembly.Slice.UserResources w d ∧
        Frame (FreshKeep i) (traceWith e sig b j).cpu.external d.cpu.external ∧
        Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external d.cpu.external) := by
    refine body.history.bind ?_
    rintro t c ⟨walk,elapsed,⟨en,value⟩,config⟩
    obtain ⟨cv,act,_⟩ := walk.traced cut.actual cut.covered
    have rp := finishAt entry.src call pre ent hist rd kp dk fresh hd mt en
    have ans := Kernel.Proofs.CopyFsReply.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitStatPath.answerLeafL
      (cost := c0+cost+m) call.env entry.here entry.src chk call rp (by omega) value
    refine ((offTrace ans act cv (fun hit => hit.2)).map (Q := WithBoundary e sig b P)
      fun _ _ _ _ _ s => ⟨reply s.1.1,s.2⟩).weaken ?_
    rintro u d ⟨⟨pick,res,fr⟩,toD⟩
    exact ⟨_,pick,res,fr,(front.trans config).trans toD⟩
  have atH := cut.actual
  subst h
  have cal := (cut.extra ⟨j,cut.order,seen⟩).calibrated
  have phys := guardedUpdatePlan cut.boot cut.covered dev reg cut.balance cal cut.held suffix.history
    (fun _ step => check step) (fun _ sub edge hit => effects cut.covered req sub edge hit)
  refine ⟨m+14,by omega,phys.history.weaken ?_⟩
  rintro t d ⟨tail0,_,typed,_,r,pick,res,fr,config⟩
  have tail := tail0.map (Q := NetRun.DenialVisit.PhysicalTick VisitInvariant w e sig b)
    fun _ _ _ _ _ s => s.1
  have hw := entry.here.boot.1
  have guarded := (pre.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ _ s => s.guarded hw).trans
    (hist.map fun _ _ _ _ _ s => (RunGuardCold.Altered.Step.ofAvoid s kept_roles).guarded hw)
  have quiet := (guarded.map (Q := RunService.QuietCpu e sig) fun _ _ _ _ _ s => s.toQuietCpu).trans
    (typed.map fun _ _ _ _ _ s => (check s.1).2.toQuietCpu)
  have kept : Frame (FreshKeepW i) (traceWith e sig b j).cpu.external d.cpu.external :=
    fr.mono fun _ hp => hp.1
  have priv := pick.post.answer.selected.ready.core.priv
  have runnable : SlotModel.Schedule.stateWord d.cpu.external i = 1 :=
    (Direct.ProcessRun.field_load d i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec pick.post.runnable)
  have away : regRax (traceWith e sig b j).cpu ≠ 34 ∧ regRax (traceWith e sig b j).cpu ≠ 35 ∧ regRax (traceWith e sig b j).cpu ≠ 36 := by
    refine ⟨?_,?_,?_⟩ <;> intro eq <;> simp [eq] at low
  exact ⟨⟨r,pick.ready (by omega) res⟩,
    transferHeld entry.src away (entry.cut (span.trans tail)).actual
      priv ((FreshKeep.guards fr).mono fun _ hp => .inr hp)
      (fun _ ne => FreshKeep.held fr ne),
    original.freshLocal (span.trans tail) priv runnable kept config,
    queue.fresh original quiet (fun s => s) kept⟩

end Kernel.Proofs.Direct.CopyGuard.Stat
