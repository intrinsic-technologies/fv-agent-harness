import Kernel.Proofs.ProcessFileBytesPathRows
import Kernel.Proofs.ProcessFileBytesStat
import Kernel.Proofs.ProcessFileBytesDents
import Kernel.Proofs.ProcessFileBytesChdir
import Kernel.Proofs.ProcessFileBytesGetcwd
import Kernel.Proofs.ProcessFileBytesVm
import Kernel.Proofs.ProcessFileBytesFork
import Kernel.Proofs.ProcessFileBytesExec
import Kernel.Proofs.ProcessFileBytesExit
import Kernel.Proofs.ProcessFileBytesKill
import Kernel.Proofs.ProcessFileBytesPipe
import Kernel.Proofs.ProcessFileBytesFcntl
import Kernel.Proofs.ProcessFileBytesClock
import Kernel.Proofs.ProcessFileBytesRouted
import Kernel.Proofs.ProcessFileBytesNetwork
import Kernel.Proofs.ProcessFileBytesTrap
import Kernel.Proofs.ProcessFileBytesRescan
import Kernel.Proofs.ProcessFilesTokenPeers

namespace Kernel.Proofs.Direct.ProcessFileBytes
open Kernel.Spec.Guarantees.ProcessView (nr)
open Kernel.Proofs.Checked.Execution (traceWith)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

private theorem remaining {r : Nat} (no : r ∉ [1,3])
    (skip : ¬ (r ∈ [0,2,4,5,6,10,12,13,14,15,21,24,28,30,31] ∨ 37 ≤ r)) :
    (r = 7 ∨ r = 8 ∨ r = 9) ∨ r = 11 ∨ r = 16 ∨ r = 17 ∨
    (18 ≤ r ∧ r ≤ 20) ∨ r = 22 ∨ r = 23 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨
    r = 29 ∨ r = 32 ∨ r = 33 ∨ (r = 34 ∨ r = 35) ∨ r = 36 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at no skip
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem otherRows (history : UserScans) (schedule : ScanBound) :
    NonWriteRow (fun n => n ∉ [1,3]) := by
  intro w e sig b j i n ip t ent call no cov adj
  by_cases ordinary : nr (traceWith e sig b) j ∈ [0,2,4,5,6,10,12,13,14,15,21,24,28,30,31] ∨
      37 ≤ nr (traceWith e sig b) j
  · exact pathRows history schedule ent call ordinary cov adj
  have resume : ResumeAnswer := resumeAnswer history schedule
  rcases remaining no ordinary with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact statRow resume ent call h cov adj
  · exact dentsRow resume ent call h cov adj
  · exact chdirRow resume ent call h cov adj
  · exact getcwdRow resume ent call h cov adj
  · exact vmRow resume ent call h cov adj
  · exact forkRow history schedule ent call h cov adj
  · exact execRow history schedule ent call h cov adj
  · exact exitRow history schedule byteRelease
      (ProcessOutside.Exec.cleanupOf ProcessOutside.Exec.cleanupBefore) ent call h cov adj
  · exact killRow history schedule byteRelease ent call h cov adj
  · exact pipeRow resume ent call h cov adj
  · exact fcntlRow resume ent call h cov adj
  · exact clockRow resume ent call h cov adj
  · exact randomRow resume ent call h cov adj
  · exact networkRow resume ent call h cov adj
  exact numberRow (num := 36) resume ProcessFiles.Token.withPeers ent call h cov adj

theorem faults (history : UserScans) (schedule : ScanBound) : TrapRow :=
  trapRow history schedule byteRelease (ProcessOutside.Exec.cleanupOf ProcessOutside.Exec.cleanupBefore)

end Kernel.Proofs.Direct.ProcessFileBytes
