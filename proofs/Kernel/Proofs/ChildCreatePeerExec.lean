import Kernel.Proofs.ChildCreatePeerSweep
import Kernel.Proofs.FileExecResult
import Kernel.Proofs.ProcessExecValidate
import Kernel.Proofs.ProcessFilePoolReply
import Kernel.Proofs.ProcessPathSemanticsPlan

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 840000
set_option backward.isDefEq.lazyWhnfCore true
set_option pp.structureInstances false
namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessSwitch
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.ProcessRun.Family
open SlotModel.Schedule (stateWord)

private theorem execAccepted {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a : PlatformState} {k l last : Nat} {i q : Fin 16} {ip : Addr}
    (original : PhysicalEntry LiveQueueVisits w e sig b k i) (ne : (1 : Fin 16) ≠ i)
    (stop : ProcessFiles.Exec.CommitStop w e sig b k i ip l a)
    (lo : k < l) (hi : l ≤ last) (user : (traceWith e sig b last).cpu.CPL = 3)
    (alive : ∀ r, k < r → r ≤ last → Transport.live ProcessView.link (traceWith e sig b r) 1)
    (run : stateWord (traceWith e sig b k).cpu.external 1 = 1)
    (old : Exclusive (traceWith e sig b k) q) :
    ∃ m d, k < m ∧ m ≤ last ∧ Approach w e sig b m d ∧
      stateWord d.cpu.external 1 = 1 ∧ Exclusive d q := by
  obtain ⟨cut,p,other,⟨num,inode,ordinary⟩,words,fr,_⟩ := stop
  have entry := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry
    original
  have initial : Exclusive a q := old.tables (fr.mono fun _ hp => .inl hp)
  have image := initial.execImage cut entry other ne inode ordinary p
  obtain ⟨m,c,lm,hi1,_,atC,img,prog,heldC⟩ :=
    byUser image (fun s => s.priv) cut.state cut.covered hi user
  obtain ⟨_,load⟩ := img.loadQ cut entry.here.boot
  have read := heldC.execBody (Q := ExecLoadOutcome w e sig b i l a num) prog entry other load
  have at1 := entry.backedVisit.forgetBacking.cut prog.physical
  obtain ⟨t,d,mt,hi2,_,atD,⟨res,heldD⟩,stage⟩ :=
    byUser read (fun s => s.priv) atC at1.covered hi1 user
  have at2 := entry.backedVisit.forgetBacking.cut stage.physical
  rcases res with done | failed
  · obtain ⟨_,context⟩ := done.contextQ cut words
    have rest := heldD.execBody (Q := ExecFreshVisit w e sig b k i) stage entry other context
    obtain ⟨r,f,tr,hi3,_,_,⟨fresh,heldF⟩,_⟩ :=
      byUser rest (fun s => s.priv) atD at2.covered hi2 user
    exact ⟨r,f,by omega,hi3,approachFresh fresh.toExecFreshReady,
      (fresh.survivors.state ne).trans run,heldF⟩
  have live : stateWord d.cpu.external i = 1 :=
    (ProcessRun.field_load d i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec (failed.runnableFrom cut))
  have peers := cut.survivors.trans (ExecSurvivors.ofHeader failed.header)
  have park := stage.park entry failed.selected.ready.core.priv live peers
  obtain ⟨_,_,rest⟩ := failed.exitPark cut words at2
    (SlotModel.ProcessRun.ExecPre.execOrigin entry stage.guarded) park
  obtain ⟨r,f,tr,hi3,_,_,exit,_,_,_,_,_,orphan,back⟩ :=
    byUser rest (fun s => s.priv) atD at2.covered hi2 user
  obtain ⟨_,u,scan,_,_,lastFrame⟩ := back.route
  have before := alive t (by omega) hi2
  rw [atD] at before
  have survivor := SlotModel.FaultDispatch.exitSurvivorFrame (u := u) (f := f)
    execExitStack orphan.entry scan.mem lastFrame ne before
  have still : stateWord f.cpu.external 1 = 1 :=
    (SlotModel.ProcessRun.Orphan.identity_state (t := 1)
      (survivor.mono fun _ hp => .inr hp)).trans ((peers.state ne).trans run)
  obtain ⟨cursors,saved⟩ := Cursors.fromExit (u := u) (f := f)
    execExitStack orphan.entry scan.mem lastFrame
  have after := back.resources failed orphan entry.here.boot
  exact ⟨r,f,by omega,hi3,approachExited exit.1 exit.2.1,still,
    cursors.exclusive (saved 1 ne) failed.resources.tables after.tables heldD⟩

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open SlotModel.Schedule (stateWord)
open ProcessView (link)

theorem Exclusive.execVisit {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {p q : Fin 16} {d j : Nat} (keep : ApproachExclusive)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j) (lt : d < j)
    (call : ProcessView.Call pin (traceWith e sig b) p d)
    (nr : (traceWith e sig b d).cpu.GPR[0].toNat = 23) (other : p ≠ 1)
    (user : (traceWith e sig b j).cpu.CPL = 3)
    (gap : ∀ u, d < u → u < j → (traceWith e sig b u).cpu.CPL ≠ 3)
    (live : ∀ u, d ≤ u → u ≤ j → Transport.live link (traceWith e sig b u) 1)
    (run : stateWord (traceWith e sig b d).cpu.external 1 = 1)
    (old : Exclusive (traceWith e sig b d) q) :
    stateWord (traceWith e sig b j).cpu.external 1 = 1 ∧ Exclusive (traceWith e sig b j) q := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono lt) call
  have pre := sim.state (cov.mono (Nat.le_of_lt lt))
  have num : (regRax (Checked.Execution.traceWith e sig b d).cpu).toNat = 23 := by
    rw [← pre]; exact nr
  have endUser := user
  rw [sim.state cov] at endUser
  rw [pre] at run old
  obtain ⟨m,lo,hi,_,denied|⟨stop,_⟩⟩ :=
    ProcessFiles.Exec.before ProcessPath.plan ProcessFiles.Exec.validate ent issued num lt (.inl endUser)
  · obtain ⟨r,x,bound,long,sa,ready,_,fr,_⟩ := ProcessFiles.Exec.savedBeforeUser
      ProcessFilePool.safeReply ent issued denied ((sim.covered.mp cov).mono hi) hi endUser
    exact Exclusive.throughApproach keep (ProcessSwitch.approachAnswer ready)
      ((workerGuard sa.answer.guards).trans run) (by omega) bound cov user gap live
      (old.tables (fr.mono fun _ hp => .inl hp))
  have alive (r : Nat) (beg : d < r) (endAt : r ≤ j) :
      Transport.live link (Checked.Execution.traceWith e sig b r) 1 := by
    rw [← sim.state (cov.mono endAt)]
    exact live r (Nat.le_of_lt beg) endAt
  obtain ⟨_,_,beg,bound,step,state,held⟩ := execAccepted ent (Ne.symm other) stop lo hi
    endUser alive run old
  exact Exclusive.throughApproach keep step state beg bound cov user gap live held

end Kernel.Proofs.Direct.ChildCreate
