import Kernel.Proofs.ProcessFilePoolExecClean
import Kernel.Proofs.ProcessFilePoolExitAlong
import Kernel.Proofs.ProcessFilePoolExecImage
import Kernel.Proofs.ProcessFilePoolGeneration
import Kernel.Proofs.FileExecPoolSpec

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool.Image
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun.Family
open ProcessFiles.Exec (PoolPlan CommitStop LoadWith ContextWith CleanupWith Fresh)
open ProcessOutside.ScheduleProof (SchedulerOf)
open ProcessOutside.Release.Live (ExitRelease Put)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {b a f : PlatformState} {k j l m : Nat} {ip : Addr}

theorem failed (occ : OccupiedAtUser) (schedule : SchedulerOf Surviving atUser)
    (release : ExitRelease) (put : Put) (cleanup : CleanupWith FsRun.Metadata)
    (ent : PhysicalEntry LiveQueueVisits w e sig b k i) (peer : i ≠ 1)
    (cut : CommitInput w e sig b k i ip j a) (words : ExecReplyWords i a.cpu.external)
    (v : ExecFailed w e sig b i j a l f) (cov : CoveredPrefix e sig b m)
    (part : Interval (traceWith e sig b) k m) (kl : k < l) (le : l ≤ m) :
    Keeps (traceWith e sig b) l m := by
  have hb := ent.here.boot
  have plan := releasePathAlong (k := l) (sig := sig) (ad := 0x123fe70) (ret := 0x201c48)
    release put peer hb.2.1 (SlotModel.Trap.Selected.ofSlot v.selected)
    v.start.pc v.start.sp v.start.arg execExitStack v.start.ret
    (v.faultResourcesFrom cut) (v.currentFrom cut)
  obtain ⟨u,c,path,hi,visit,keep,retains,span,sub⟩ :=
    KeyHandoff.before_user plan.toPrefix v.state v.covered
      (fun hit => hit.control.1.1.1.1.priv.1) le part.user
  have lo := path.fold (fun q _ => l ≤ q) (Nat.le_refl _)
    (fun _ _ _ _ h _ _ => Nat.le.step h)
  obtain ⟨_,atC,_⟩ := path.traced v.state v.covered
  obtain ⟨rows,along⟩ := keep v.state v.covered
  have balance : FsRun.Balanced (traceWith e sig b u).cpu.external := by
    rw [atC]
    exact (RunGuardCold.CleanupTables.visit execExitStack visit v.resources.tables).balanced
  intro fd o inode held
  exact fromSweep lo hi rows (generations along) balance
    (afterDrop occ schedule cleanup ent cut words v visit retains span sub atC cov part (by omega) hi)
    (occ hb cov part.user) held

theorem accepted (occ : OccupiedAtUser) (schedule : SchedulerOf Surviving atUser)
    (sweep : ProcessOutside.Release.Live.ExecSweep) (release : ExitRelease) (put : Put)
    (load : LoadWith FsRun.Metadata) (context : ContextWith FsRun.Metadata)
    (fresh : Fresh) (cleanup : CleanupWith FsRun.Metadata)
    (ent : PhysicalEntry LiveQueueVisits w e sig b k i) (peer : i ≠ 1)
    (stop : CommitStop w e sig b k i ip j a) (cov : CoveredPrefix e sig b m)
    (part : Interval (traceWith e sig b) k m) (kj : k < j) (le : j ≤ m) :
    Keeps (traceWith e sig b) j m := by
  obtain ⟨cut,_,other,⟨n,src,ordinary⟩,words,_⟩ := stop
  have hb := ent.here.boot
  have plan := ExecSweep.image peer sweep put cut other src ordinary
  obtain ⟨l,c,path,hi,visit,_,rows,along⟩ :=
    KeyHandoff.before_user plan.toPrefix cut.state cut.covered
      (fun hit => (ExecImageTick.guarded hb.1 hit).priv) le part.user
  have lo := path.fold (fun q _ => j ≤ q) (Nat.le_refl _)
    (fun _ _ _ _ h _ _ => Nat.le.step h)
  have balance : FsRun.Balanced (traceWith e sig b l).cpu.external := by
    rw [visit.state]
    exact visit.resources.tables.balanced
  obtain ⟨_,read⟩ := load visit cut hb
  obtain ⟨t,lt,tm,head,result,_⟩ := body hb.1 read visit.state visit.covered hi part.user
  intro fd o inode held
  refine fromSweep lo hi rows (generations along) balance ?_ (occ hb cov part.user) held
  intro f desc u previous
  refine head.trans ?_ lt previous
  intro g row x current
  rcases result with good | bad
  · exact mapped occ schedule context fresh ent cut words good rfl cov part (by omega) tm current
  exact failed occ schedule release put cleanup ent peer cut words bad cov part (by omega) tm current

theorem execRow (occ : OccupiedAtUser) (schedule : SchedulerOf Surviving atUser)
    (front : PoolPlan) (sweep : ProcessOutside.Release.Live.ExecSweep)
    (release : ExitRelease) (put : Put)
    (load : LoadWith FsRun.Metadata) (context : ContextWith FsRun.Metadata)
    (fresh : Fresh) (cleanup : CleanupWith FsRun.Metadata) : Row (fun n => n = 23) := by
  unfold Row
  dsimp only
  intro w e sig b k i n ip m ent call nr cov part retain fd o inode held
  have peer : i ≠ 1 := by
    intro eq
    apply retain eq
    rw [nr]
    decide
  obtain ⟨j,a,path,hi,stop⟩ :=
    KeyHandoff.before_user (front ent call nr) rfl ent.here.covered (fun h => h.1)
      part.order part.user
  have lo := path.fold (fun q _ => k+1 ≤ q) (Nat.le_refl _)
    (fun _ _ _ _ h _ _ => Nat.le.step h)
  obtain ⟨_,atA,ticks⟩ := path.traced rfl ent.here.covered
  have head : Keeps (traceWith e sig b) (k+1) j :=
    keepsOfFrames fun q low high => (ticks q low high).2.1.mono fun _ hp => tableBytes hp
  rcases stop with answer | commit
  · exact head.trans (fromScheduled occ schedule ent (.answer answer) atA cov lo hi
      (fun q low high => part.quiet q (by omega) high) part.user
      (fun q low high => part.live q (by omega) high)) lo held
  exact head.trans (accepted occ schedule sweep release put load context fresh cleanup
    ent peer commit cov part lo hi) lo held

end Kernel.Proofs.Direct.ProcessFilePool.Image
