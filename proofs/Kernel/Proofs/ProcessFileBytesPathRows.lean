import Kernel.Proofs.ProcessFileBytesOpen
import Kernel.Proofs.ProcessFileBytesPoll
import Kernel.Proofs.ProcessFileBytesRead
import Kernel.Proofs.ProcessFileBytesRelease
import Kernel.Proofs.ProcessFileBytesResolve
import Kernel.Proofs.ProcessFileBytesRetry
import Kernel.Proofs.ProcessFileBytesWait
import Kernel.Proofs.ProcessFilesOpenEffectParent
import Kernel.Proofs.ProcessOutChmod
import Kernel.Proofs.ProcessOutMkdirRow
import Kernel.Proofs.ProcessOutMkdirZero
import Kernel.Proofs.ProcessOutOpenBytesRow
import Kernel.Proofs.ProcessOutReleaseComplete
import Kernel.Proofs.ProcessOutRemoveBytes
import Kernel.Proofs.ProcessOutRenameBytes
import Kernel.Proofs.ProcessOutRenameResolvePlan
import Kernel.Proofs.ProcessOutsideArch
import Kernel.Proofs.ProcessOutsideDenied
import Kernel.Proofs.ProcessOutsideEnter
import Kernel.Proofs.ProcessOutsideGetpid
import Kernel.Proofs.ProcessOutsideSeek

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open ProcessOutside (arrivalPlan denyWithPeers resolvePrefix inodePutIntact clearFrames)
open ProcessFilePool (wideAnswer)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

theorem pathRows (history : UserScans) (schedule : ScanBound) :
    NonWriteRow (fun n => n ∈ [0,2,4,5,6,10,12,13,14,15,21,24,28,30,31] ∨ 37 ≤ n) := by
  intro w e sig b j i n ip l ent call num cov adj
  have resume : ResumeAnswer := resumeAnswer history schedule
  rcases num with num | big
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at num
    rcases num with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact readRows history schedule ent call (.inl h) cov adj
    · exact readRows history schedule ent call (.inr h) cov adj
    · exact openRow arrivalPlan denyWithPeers wideAnswer resume
        (ProcessOutside.OpenVisit.permitted resolvePrefix clearFrames inodePutIntact
          SlotModel.FsRun.SysOpen.Effect.parentPermission) ent call h cov adj
    · exact releaseRow resume ProcessOutside.Release.survivingPeers ent call (.inl h) cov adj
    · exact numberRow (num := 6) resume ProcessOutside.seekWithPeers ent call h cov adj
    · exact chmodRow arrivalPlan denyWithPeers wideAnswer resume
        (ProcessOutside.Chmod.permitted resolvePrefix) ent call h cov adj
    · exact mkdirRow arrivalPlan denyWithPeers wideAnswer resume
        (ProcessOutside.Mkdir.permitted resolvePrefix) ent call h cov adj
    · exact removeRow arrivalPlan wideAnswer resume
        (ProcessOutside.Remove.permitted resolvePrefix inodePutIntact) ent call (.inl h) cov adj
    · exact removeRow arrivalPlan wideAnswer resume
        (ProcessOutside.Remove.permitted resolvePrefix inodePutIntact) ent call (.inr h) cov adj
    · exact pathRow (num := 15) arrivalPlan denyWithPeers wideAnswer resume
        (by unfold ProcessFiles.CheckedNumber; decide)
        (ProcessOutside.Rename.permitted resolvePrefix inodePutIntact) ent call h cov adj
    · exact numberRow (num := 21) resume ProcessOutside.archWithPeers ent call h cov adj
    · exact waitRow history schedule ent call h cov adj
    · exact releaseRow resume ProcessOutside.Release.survivingPeers ent call (.inr h) cov adj
    · exact pollRow history schedule ent call h cov adj
    exact numberRow (num := 31) resume ProcessOutside.pidWithPeers ent call h cov adj
  exact refusedRow resume ProcessOutside.refusedWithPeers ent call big cov adj

end Kernel.Proofs.Direct.ProcessFileBytes
