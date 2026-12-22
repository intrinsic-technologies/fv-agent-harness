import Kernel.Proofs.ScheduleRunQueueChoose
import Kernel.Proofs.ScheduleRunQueueReloadFrame
import Kernel.Proofs.AssemblyRetryLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (ServiceCut VisitInvariant AtCut PhysicalPlan Scanned QueueCut
  AnswerFrom Transfer)
open SlotModel.SysTransition (AtSchedule)
open Assembly.Slice (AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 490000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {u : Option (Fin 16)} {start k : Nat} {i : Fin 16}

theorem ParkFacts.scanQueue (p : ParkFacts w e sig b u 0x2070b2 false k x)
    (cut : AtCut VisitInvariant w e sig b start k x)
    (prior : ParkLocal (traceWith e sig b) k x)
    (entry : AtSchedule (view x)) (old : Transfer (traceWith e sig b) start k)
    (queue : QueueCut e sig b k x) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      Scanned w e sig b start l y ∧ ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y) k x := by
  have transfer : ∀ {t z}, AtCut VisitInvariant w e sig b start t z → k ≤ t →
      AnswerFrom (traceWith e sig b) k t z → Transfer (traceWith e sig b) start t := by
    intro t z now time answered q call live
    have known := old q call (fun i lo hi => live i lo (Nat.le_trans hi time))
    have priv : (traceWith e sig b k).cpu.CPL = 0 := by rw [p.actual]; exact p.ready.core.priv
    rw [now.actual]
    refine answered q (known.2 fun use => ?_) fun i lo hi => live i (Nat.le_trans cut.order lo) hi
    exact absurd use.1 (by rw [priv]; decide)
  obtain ⟨d,pos,path⟩ := p.firstTrace entry
  refine parkContinue cut p.seen ⟨d,pos,prior.scanQueuePlan cut p path queue⟩ ?_
  rintro t z now time ⟨⟨⟨stop,keep,priv⟩,moved⟩,current⟩
  rcases stop with done | ⟨_,_,facts,limit,run,pop⟩
  · exact ⟨0,.here ⟨⟨done,transfer now time (keep.kernel p.actual priv)⟩,moved,current⟩⟩
  obtain ⟨_,_,tail⟩ := facts.popAnswerQueue (n := 16) now moved
    p.actual time limit keep run pop current
  refine ⟨_,tail.history.weaken ?_⟩
  rintro r c ⟨span,len,⟨⟨next,ans⟩,inputs⟩,last⟩
  exact ⟨⟨next.scanStop,transfer (now.advanceSeen facts.seen span) (by omega) ans⟩,inputs,last⟩

theorem answerStopQueue
    (cut : AtCut VisitInvariant w e sig b start k x)
    (stop : AnswerStop w e sig b start i k x)
    (old : Transfer (traceWith e sig b) start k)
    (svc : ServiceCut (traceWith e sig b) k) (ready : RankedVisitInputs x)
    (queue : QueueCut e sig b k x) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      Scanned w e sig b start l y ∧ ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y) k x := by
  obtain ⟨_,p⟩ := stop
  have facts := p.waitingScan.parkFacts (by
    intro v eq
    obtain rfl := Option.some.inj eq
    exact p.reply)
  exact facts.scanQueue cut ⟨svc,ready⟩ p.atSchedule old queue

end Kernel.Proofs.Direct.RunGuardCold
