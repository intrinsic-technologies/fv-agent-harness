import Kernel.Proofs.ChildCreatePeerAnswer
import Kernel.Proofs.ProcessSwitchFault
import Kernel.Proofs.FlowCertAssemblyFaultResources

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore true
namespace Kernel.Proofs.Direct.ChildCreate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord)
open SlotModel.FsRecovery.Close (Retains)
open NetRun.DenialVisit (PhysicalEntry ServiceVisits)
open ProcessView (link)
open ProcessSwitch (byUser)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y c : PlatformState} {p q : Fin 16} {d j cost t : Nat}

private theorem faultTables (h : FaultDecision w e sig b d x y p cost t c)
    (other : p ≠ 1) : Cursors x.cpu.external c.cpu.external ∧ Survives x c 1 := by
  obtain ⟨_,_,_,_,round,_,_,_,exit⟩ := h.history
  obtain ⟨_,_,z,pick,_,_,_,_,_,_,fr⟩ := round.history
  obtain ⟨_,_,_,first,_,_,_,last,_,u,_,_,_,_,orphan,_,_,_,out,_⟩ := pick.history
  have pre : Frame FsRun.TableBytes x.cpu.external first.cpu.external :=
    orphan.entry.records.mono fun _ hp => hp.records
  have pop : Frame Inputs u.cpu.external z.cpu.external :=
    out.sched.run.frame.mono fun _ => .inl
  obtain ⟨mid,others⟩ := Cursors.fromExit (z := last) (u := u) (f := z)
    ⟨by decide,by decide⟩ orphan.out out.mem pop
  have post : Frame FsRun.TableBytes z.cpu.external c.cpu.external := by
    refine (fr.mono ?_).trans (exit.frame.mono fun _ hp => hp.records.input)
    intro a ha
    have := ha.records.2
    exact ⟨ha.records.input,by unfold Window; omega⟩
  obtain ⟨cells,held⟩ := others 1 (Ne.symm other)
  exact ⟨((Cursors.tables pre).trans mid).trans (Cursors.tables post),
    ((pre.mono fun _ hp => .inr (.inl ⟨1,hp⟩)).trans cells).trans
      (post.mono fun _ hp => .inr (.inl ⟨1,hp⟩)),
    ((Retains.of_frame pre).trans held).trans (Retains.of_frame post)⟩

theorem Exclusive.faultVisit (keep : ApproachExclusive)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j) (lt : d < j)
    (fault : ProcessBoundary.Fault w e sig b d p) (other : p ≠ 1)
    (user : (traceWith e sig b j).cpu.CPL = 3)
    (gap : ∀ u, d < u → u < j → (traceWith e sig b u).cpu.CPL ≠ 3)
    (live : ∀ u, d ≤ u → u ≤ j → Transport.live link (traceWith e sig b u) 1)
    (run : stateWord (traceWith e sig b d).cpu.external 1 = 1)
    (old : Exclusive (traceWith e sig b d) q) :
    stateWord (traceWith e sig b j).cpu.external 1 = 1 ∧ Exclusive (traceWith e sig b j) q := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  have first := sim.state (cov.mono (Nat.le_of_lt lt))
  have stop := user
  rw [sim.state cov] at stop
  have current := live d (Nat.le_refl _) (Nat.le_of_lt lt)
  rw [first] at run current old
  obtain ⟨entry,trap⟩ := fault
  have src : PhysicalEntry ServiceVisits w e sig b d p :=
    ⟨entry.start,entry.src,entry.tr,entry.log,entry.here,entry.before,entry.balance,
      entry.calibrated,entry.pid,⟨entry.prior.1,entry.prior.2.1⟩,
      ⟨entry.current.1,entry.current.2.1⟩⟩
  have queue := (entry.prior.2.2 (.inl entry.src.user.cpu.ready.slot.user.cpl)).1
  obtain ⟨_,_,_,_,plan⟩ := RunGuardCold.PhysicalEntry.trapIngressQueue src trap queue
  obtain ⟨m,a,lo,hi,path,_,exit,pre,bound,prior,files,qD⟩ :=
    byUser plan (fun tick => tick.priv) rfl entry.here.covered lt stop
  have cut := src.backedVisit.forgetBacking.cut path
  obtain ⟨_,_,reap⟩ := exit.decisionQueue src pre bound prior files cut qD
  obtain ⟨n,z,lo',hi',_,_,out,hist,_⟩ :=
    byUser reap (fun tick => tick.priv) cut.actual cut.covered hi stop
  have common := out.commons hist src.here src.src src.tr src.log rfl
  have scan := out.waiting src.here src.src src.tr src.log rfl common
  have facts := scan.parkFacts (fun _ no => nomatch no)
  have frame := out.survivorFrame (Ne.symm other) current
  have still : stateWord z.cpu.external 1 = 1 :=
    (SlotModel.ProcessRun.Orphan.identity_state (t := 1) (frame.mono fun _ hp => .inr hp)).trans run
  obtain ⟨cursors,cells⟩ := faultTables out other
  have after := (out.resources src.here src.src src.tr src.log).tables
  have held := cursors.exclusive cells src.src.resources.tables after old
  refine Exclusive.throughApproach (w := w) keep (m := n) ?_ still (by omega) hi' cov user gap live held
  refine ⟨_,_,facts,?_⟩
  rcases out.choice with ⟨_,absent⟩ | ⟨s,first,choice⟩
  · exact (absent 1 (Ne.symm other) current).elim
  rcases choice with ⟨wait,atRetry,sp,stack⟩ | ⟨ready,pick⟩
  · have hit := out.waitingRetry first wait atRetry sp stack
    refine .inl ⟨_,by omega,(facts.retryTrace hit rfl).weaken ?_⟩
    rintro r a ⟨fr,_,retry,before⟩
    exact ⟨.inr (.inl ⟨_,_,_,_,retry,before⟩),fr⟩
  exact .inr ⟨s,ready,.inl pick⟩

end Kernel.Proofs.Direct.ChildCreate
