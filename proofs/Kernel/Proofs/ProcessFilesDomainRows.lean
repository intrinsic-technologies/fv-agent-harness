import Kernel.Proofs.ProcessFilesDomainDup
import Kernel.Proofs.ProcessFilesDomainExec
import Kernel.Proofs.ProcessFilesDomainWrite
import Kernel.Proofs.ProcessFilesDomainScan
import Kernel.Proofs.ProcessFileRegularDenial
import Kernel.Proofs.ProcessFileRegularScalar
import Kernel.Proofs.ProcessFileRegularPark
import Kernel.Proofs.ProcessFileRegularClose
import Kernel.Proofs.ProcessFileRegularSeek
import Kernel.Proofs.ProcessFileRegularDup
import Kernel.Proofs.ProcessFileRegularReadRetry
import Kernel.Proofs.ProcessFileRegularReadvRow
import Kernel.Proofs.ProcessFileRegularReadvTop
import Kernel.Proofs.ProcessFilesWriteLeafDispatch
import Kernel.Proofs.ProcessFilesOpenEffectPreserve
import Kernel.Proofs.ProcessFilesOpenEffectBytes
import Kernel.Proofs.ProcessFileStatPreserved
import Kernel.Proofs.ProcessFilesChmodDomain
import Kernel.Proofs.ProcessFilesChmodRow
import Kernel.Proofs.ProcessFilesListRow
import Kernel.Proofs.ProcessFilesMkdirDomain
import Kernel.Proofs.ProcessFilesRemoveDomain
import Kernel.Proofs.ProcessFilesRemoveRow
import Kernel.Proofs.ProcessFilesRenameDomain
import Kernel.Proofs.ProcessFilesRenameRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open SlotModel.FsRun.SysOpen.Effect (copySemantics)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

theorem Domain.retryRead : Regular.RetryRow Domain 0 :=
  Regular.readRetry (P := Domain) (fun _ change old => old.frame change.keep)
    (fun fr old => old.read fr)

theorem Domain.retryReadv : Regular.RetryRow Domain 2 :=
  Regular.readvRetry (P := Domain) Regular.readvMotion (fun _ change old => old.frame change.keep)

theorem Domain.fileCalls (plan : ProcessPath.DomainPlan) (answer : Regular.AfterAnswer Domain)
    (park : Regular.AfterPark Domain) :
    Regular.CallRow Domain (fun nr => nr ∈ [0,1,2,4,5,6,8,10,11,12,14,15,28]) := by
  have deny : Regular.DenialRow Domain := Regular.denied Domain.replyFrame answer
  have scalar : Regular.ScalarRow Domain := Regular.scalar Domain.replyFrame answer
  have blocked : Regular.BlockedRow Domain := Regular.blocked Domain.wakeFrame park
  intro w e sig b j i n ip l ent call which cov next old
  simp only [List.mem_cons,List.not_mem_nil,or_false] at which
  rcases which with nr | nr | nr | nr | nr | nr | nr | nr | nr | nr | nr | nr | nr
  · exact Regular.readRow scalar blocked Regular.readDomain ent call nr cov next old
  · exact WriteLeaf.callRow scalar blocked
      (WriteLeaf.atResultOfMoved (P := Domain) (fun h fs move => h.moved fs move))
      ent call nr cov next old
  · exact Regular.readvRow (P := Domain) Regular.readvMotion
      (fun _ change d => d.frame change.keep) Domain.replyFrame scalar blocked
      ent call nr cov next old
  · exact Regular.openDomainRow plan deny Domain.replyFrame answer Regular.openDomain
      ent call nr cov next old
  · exact Regular.closeRow Domain.replyFrame answer Domain.closeAt ent call nr cov next old
  · exact Regular.seekRow Domain.replyFrame answer Domain.seekAt ent call nr cov next old
  · exact Regular.statRow deny scalar Regular.statDomain ent call nr cov next old
  · exact Regular.chmodRowOf deny scalar Regular.chmodDomain ent call nr cov next old
  · exact Regular.listRow deny scalar Regular.listDomain ent call nr cov next old
  · exact Regular.mkdirDomainRow plan copySemantics deny scalar ent call nr cov next old
  · exact Regular.removeRow plan.plan deny scalar removeDomain ent call nr cov next old
  · exact renameRow plan.plan deny scalar (renameDomain plan) ent call nr cov next old
  · exact Regular.dupRow Domain.replyFrame answer Domain.dupAt ent call nr cov next old

end Kernel.Proofs.Direct.ProcessFiles
