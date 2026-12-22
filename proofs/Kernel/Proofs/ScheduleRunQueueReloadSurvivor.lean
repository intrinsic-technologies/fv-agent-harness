import Kernel.Proofs.ScheduleRunQueueReloadReturn
import Kernel.Proofs.ScheduleRunQueueReloadInstall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (AtCut PhysicalPlan VisitInvariant Waiting Answer ServiceCut)
open Assembly.Slice (UserResources)
open SlotModel.Schedule (roundSlot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x c z : PlatformState} {k l cost t total : Nat} {i v : Fin 16} {ret : Addr}

theorem ParkLanding.returnQueueKept (h : ParkLanding w e sig b i ret k x)
    (ready : RankedVisitInputs x)
    (saved : AnswerRestore w e sig b i ret k x → UserResources w x →
      RankedVisitPlan w e sig (ReloadResult w e sig b x k) k x) :
    RankedVisitPlan w e sig (ReloadResult w e sig b x k) k x := by
  cases (h.peers i (.inl h.owner.runnable)).2 with
  | blocked wait _ _ => exact absurd (h.run.symm.trans wait) (by decide)
  | saved _ reply => exact saved (h.saved reply) h.resources
  | fresh _ ctx lo hi => exact ⟨157,by decide,h.freshQueueKept ctx lo hi ready⟩

theorem Survivor.smallerQueueKept (s : Survivor w e sig b i v ret k x cost t z total l c)
    (p : AnswerRestore w e sig b i ret k x)
    (h : Reclaimed w e sig b i ret k x cost t z)
    (prior : ReloadKeep x c) (ready : RankedVisitInputs c)
    (again : ∀ {j y}, alive y < alive x → ParkLanding w e sig b v 0x2071d0 j y → RankedVisitInputs y →
      RankedVisitPlan w e sig (ReloadResult w e sig b y j) j y) :
    RankedVisitPlan w e sig (ReloadResult w e sig b x k) l c := by
  have src := s.source p h.data h.system h.off h.common h.resources
  have smaller := s.smallerAtScan p
  have facts := src.waitingScan.parkFacts (fun _ eq => by contradiction)
  obtain ⟨_,act,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
  have time := h.pick.elapsed
  have elapsed := s.decision.elapsed
  have kl : k ≤ l := by omega
  have keep (q : Fin 16) (old : Waiting (traceWith e sig b k) q)
      (live : Transport.live ProcessRun.lm (traceWith e sig b l) q) : Waiting c q := by
    rw [act] at old
    exact s.decision.waitingAt old live
  rcases s.cursor with ⟨wait,cursor,sp,stack⟩ | ⟨scan,pick⟩
  · have hit : WaitingRetry false 0 v.val 0x2071d0 (view c) := by
      refine ⟨v.isLt,?_,?_,cursor,sp,stack⟩
      · intro j hj
        have lt : (roundSlot 0 j).val < v.val := by
          change (0 + j) % 16 < v.val
          omega
        exact (s.earlier _ lt).2
      rw [s.slot]
      exact wait
    have plan := facts.retryTrace hit rfl
    refine ⟨_,?_,(plan.history.map (Q := RankedKnown w e sig)
      fun _ _ _ _ _ step => .kernel (.retry step)
        (.ofRoles ((step.frame p.boot.1).mono fun _ hp => .inl (.inl hp))) step.root.1.1.1.priv.2).weaken ?_⟩
    · omega
    rintro _ _ ⟨log,len,frame,bound,entry,prev⟩
    obtain ⟨ep,slots⟩ := ParkEndpoint.scan p.boot.1 src.ready.dma log
    refine ⟨⟨.inr ⟨_,_,_,_,_,_,entry,prev,.inl (Nat.lt_of_le_of_lt bound smaller)⟩,?_⟩,
      prior.trans ⟨⟨ep,(slots 0).saved⟩,queueScanFrame p.boot.1 log⟩⟩
    intro q old live
    exact Answer.kernel entry.facts.ready.core.priv
      (KeepsWaiting.park frame q (keep q old (live l kl (by omega))))
  obtain ⟨owner,_,pos,plan⟩ := facts.installQueueTrace src.kernel (.inr rfl) (.inl pick) scan.run
  apply rankedVisitAfter (plan.history.map (Q := RankedKnown w e sig)
    fun _ _ _ _ _ step => .kernel (.install (owner := owner) step)
      (.ofRoles step.1.1.2.roles) step.1.1.1.check.priv.2) pos
  rintro j y ⟨_,len,⟨⟨landing,bound,carry⟩,endpoint,slots⟩,words⟩
  have lt := Nat.lt_of_le_of_lt bound smaller
  obtain ⟨m,positive,tail⟩ := again lt landing (ready.after endpoint)
  obtain ⟨_,atY,_⟩ := landing.edges.traced (b₀ := b) rfl covered_zero
  refine ⟨m,positive,tail.history.weaken ?_⟩
  rintro _ _ ⟨_,lo,⟨post,ans⟩,next⟩
  refine ⟨⟨ParkNext.earlier post (Nat.le_of_lt lt),ans.restart (by omega) (by omega) ?_⟩,
    (prior.trans ⟨⟨endpoint,(slots 0).saved⟩,words⟩).trans next⟩
  intro q old live
  rw [atY]
  exact carry q (keep q old (live l kl (by omega)))

end Kernel.Proofs.Direct.RunGuardCold
