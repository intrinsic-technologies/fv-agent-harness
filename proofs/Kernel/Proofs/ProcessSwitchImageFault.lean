import Kernel.Proofs.ProcessSwitchImageSimple
import Kernel.Proofs.ProcessSwitchSurvivorReads
import Kernel.Proofs.UserFaultDecisionMemory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord)
open Assembly.Slice (PeerFrame UserResources ExecFreshReady)
open NetRun.DenialVisit (PhysicalEntry ServiceVisits LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 630000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k l : Nat} {i v : Fin 16} {P : PlatformState → Prop}

open SlotModel.FaultDispatch (CleanupStep)

theorem faultReads {y c : PlatformState} {total : Nat}
    (out : FaultDecision w e sig b k x y v total l c) (ne : i ≠ v) :
    Frame (UserState.Reads i) x.cpu.external c.cpu.external := by
  obtain ⟨_,_,_,_,round,_,exit,_,finish⟩ := out.history
  obtain ⟨_,_,_,pick,_,span,_,_,_,_,outside⟩ := round.history
  obtain ⟨_,_,_,d,_,_,_,_,_,_,_,_,_,_,orphan,_,_,_,after,_⟩ := pick.history
  have hw := out.ctx.ready.world
  have kept := orphanReads orphan.out ⟨by decide,by decide⟩ orphan.path ne
  rintro p (slot | page | desc)
  · have enter : peek d.cpu.external p = peek x.cpu.external p :=
      orphan.entry.kernel.fold (fun _ z => peek z.cpu.external p = peek x.cpu.external p)
        (orphan.first p (.inr (.inr (.inr (.inr ⟨i,ne,slot⟩))))) fun _ _ _ _ prev _ hit =>
          (hit.memory p (.inr ⟨i,slot⟩)).trans prev
    exact (checkedSlots (w := w) exit (fun h => h.1.1) hw i p slot).trans
      ((checkedSlots (w := w) span (fun h => h.1.1) hw i p slot).trans
        ((CleanupStep.slotFrame after.path hw i p slot).trans
          ((kept p (.inl slot)).trans enter)))
  · obtain ⟨_,disp,ex⟩ := orphan.entry.call.path
    have area := page.1
    have input := Inputs.tables area
    have first := orphan.first p (.inr (.inr (.inl area)))
    have enter := (ex.run.tables p area).trans ((disp.arrived.tables p area).trans first)
    have low := (kept p (.inr (.inl page))).trans enter
    have middle := (SlotModel.ProcessRun.Orphan.final_tables after.mem p area).trans low
    have sched := (after.sched.run.frame p (.inl input)).trans middle
    have endRound := outside p ⟨input,by unfold BootPT.area at area; unfold Window; omega⟩
    exact (finish.frame p input).trans (endRound.trans sched)
  exact (((orphan.schedulerTables after).trans
    (checkedTables (w := w) span fun h => h.1.1)).trans
    (checkedTables (w := w) exit fun h => h.1.1)).fields p desc

theorem faultImage
    (entry : PhysicalEntry LiveQueueVisits w e sig b k v)
    (trap : UserRun.AtTrap w sig (k+1) v (traceWith e sig b (k+1))) (ne : i ≠ v)
    (live : Transport.live ProcessRun.lm (traceWith e sig b k) i)
    (lt : k < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ImageCut w e sig b i k l := by
  have src : PhysicalEntry ServiceVisits w e sig b k v :=
    ⟨entry.start,entry.src,entry.tr,entry.log,entry.here,entry.before,entry.balance,
      entry.calibrated,entry.pid,⟨entry.prior.1,entry.prior.2.1⟩,
      ⟨entry.current.1,entry.current.2.1⟩⟩
  have queue := (entry.prior.2.2 (.inl entry.src.user.cpu.ready.slot.user.cpl)).1
  obtain ⟨_,_,_,_,plan⟩ := RunGuardCold.PhysicalEntry.trapIngressQueue src trap queue
  obtain ⟨m,d,lo,hi,path,_,exit,pre,bound,prior,files,qD⟩ :=
    byUser plan (fun tick => tick.priv) rfl entry.here.covered lt user
  have cut := src.backedVisit.forgetBacking.cut path
  obtain ⟨_,_,reap⟩ := exit.decisionQueue src pre bound prior files cut qD
  obtain ⟨t,c,lo',hi',_,_,out,hist,_⟩ :=
    byUser reap (fun tick => tick.priv) cut.actual cut.covered hi user
  have common := out.commons hist src.here src.src src.tr src.log rfl
  have scan := out.waiting src.here src.src src.tr src.log rfl common
  have facts := scan.parkFacts (fun _ no => nomatch no)
  refine ImageCut.ofApproach (by omega : k < t) hi' ⟨_,_,facts,?_⟩
    ((out.survivorFrame ne live).mono fun _ hp => hp.survivor) (faultReads out ne)
    ((out.survivorFrame ne live).mono fun _ hp => .inl (.inr (.inl hp)))
    (peerOwner facts (fun h => nomatch h))
  rcases out.choice with ⟨_,absent⟩ | ⟨s,first,choice⟩
  · exact (absent i ne live).elim
  rcases choice with ⟨wait,atRetry,sp,stack⟩ | ⟨run,pick⟩
  · have hit := out.waitingRetry first wait atRetry sp stack
    refine .inl ⟨_,by omega,(facts.retryTrace hit rfl).weaken ?_⟩
    rintro r a ⟨fr,_,retry,before⟩
    exact ⟨.inr (.inl ⟨_,_,_,_,retry,before⟩),fr⟩
  exact .inr ⟨s,run,.inl pick⟩

end Kernel.Proofs.Direct.ProcessSwitch
