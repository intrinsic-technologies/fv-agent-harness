import Kernel.Proofs.ProcessFileBytesExecFront
import Kernel.Proofs.ProcessFileBytesExecBody
import Kernel.Proofs.ProcessFileBytesExecFailed
import Kernel.Proofs.ProcessFileBytesRescan
import Kernel.Proofs.ProcessExecValidate
import Kernel.Proofs.ProcessExecCommitFresh
import Kernel.Proofs.FileExecOutside
import Kernel.Proofs.ProcessOutExecImageAlong
import Kernel.Proofs.ProcessOutExecRow
import Kernel.Proofs.ProcessOutRenameResolvePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open ProcessOutside.Exec (Load ImageAlong ReleaseAlong Cleanup)
open ProcessFiles.Exec (CommitStop)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun.Family
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {b a d c f z : PlatformState} {k j n l m t u : Nat} {ip : Addr}

theorem byteImage : ImageAlong := by
  intro w e sig b k i ip j a n cut other src ordinary
  exact ProcessOutside.Exec.imageAlong ProcessOutside.Release.Live.execSweep
    (ProcessOutside.Release.Live.ofIntact ProcessOutside.inodePutIntact ⟨a.cpu.oracle,0⟩)
    cut other src ordinary

theorem Image.accepted (history : UserScans) (schedule : ScanBound)
    (sweep : ImageAlong) (release : ReleaseAlong) (cleanup : Cleanup)
    (load : Load) (context : ProcessOutside.Exec.Context)
    (ent : PhysicalEntry LiveQueueVisits w e sig b k i)
    (stop : CommitStop w e sig b k i ip j a) (cov : CoveredPrefix e sig b m)
    (adj : Adjacent (traceWith e sig b) k m) (kj : k < j) (le : j ≤ m)
    (front : Protected (traceWith e sig b) (k+1) j) :
    Backward (traceWith e sig b) (k+1) m := by
  obtain ⟨cut,_,other,⟨n,src,ordinary⟩,words,_⟩ := stop
  have hb := ent.here.boot
  have plan := sweep cut other src ordinary
  obtain ⟨l,c,path,hi,visit,_,along⟩ :=
    KeyHandoff.before_user plan.toPrefix cut.state cut.covered
      (fun hit => (ExecImageTick.guarded hb.1 (ExecImageTickS.old hit)).priv) le adj.later
  have lo := path.fold (fun q _ => j ≤ q) (Nat.le_refl _)
    (fun _ _ _ _ h _ _ => Nat.le.step h)
  have rows : Along (traceWith e sig b) j l := along
  obtain ⟨_,read⟩ := load visit cut hb
  obtain ⟨t,lt,tm,head,result,_⟩ :=
    Image.body hb.1 read visit.state visit.covered hi adj.later
  have kept := (front.trans rows.protectedRows lo).trans head lt
  rcases result with good | bad
  · exact Image.mapped history schedule context ent cut words good cov adj (by omega) tm kept
  exact Image.failed history schedule release cleanup ent cut words bad cov adj (by omega) tm kept

theorem execRow (history : UserScans) (schedule : ScanBound) : NonWriteRow (fun r => r = 23) := by
  intro w e sig b k i n ip m ent call nr cov adj
  have plan := ProcessFiles.Exec.frontWithPeers
    (ProcessFiles.Exec.outsideResolver ProcessOutside.resolvePrefix)
    ProcessFiles.Exec.validate ProcessFilePool.safeReply ent call nr
  obtain ⟨j,a,path,hi,stop⟩ := KeyHandoff.before_user plan rfl ent.here.covered
    (fun hit => hit.1) adj.order adj.later
  have lo := path.fold (fun q _ => k+1 ≤ q) (Nat.le_refl _)
    (fun _ _ _ _ h _ _ => Nat.le.step h)
  obtain ⟨_,atA,ticks⟩ := path.traced rfl ent.here.covered
  have kept : Protected (traceWith e sig b) (k+1) j :=
    fun v _ q low high => tickRegion (k := q) (o := obsWith e sig b q) (ticks q low high) v
  rcases stop with answer | commit
  · exact fromAnswer (resumeAnswer history schedule) ent cov adj lo hi atA answer kept
  exact Image.accepted history schedule byteImage byteRelease
    (ProcessOutside.Exec.cleanupOf ProcessOutside.Exec.cleanupBefore)
    (ProcessOutside.Exec.loadOf ProcessOutside.Exec.loadBefore)
    (ProcessOutside.Exec.contextOf ProcessOutside.Exec.contextBefore ProcessFiles.Exec.fresh)
    ent commit cov adj lo hi kept

end Kernel.Proofs.Direct.ProcessFileBytes
