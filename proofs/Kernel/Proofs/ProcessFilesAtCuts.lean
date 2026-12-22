import Kernel.Proofs.FileHistoryAssemble
import Kernel.Proofs.ProcessSwitchAnswerReturns
import Kernel.Proofs.ProcessChildrenPhysical
import Kernel.Proofs.ProcessFileRegularFrame
import Kernel.Proofs.ProcessFilesDomainComplete
import Kernel.Proofs.FileExecHistory
import Kernel.Proofs.ProcessExecCommitRun
import Kernel.Proofs.ProcessOutExecFiles
import Kernel.Proofs.ProcessFileBlocksFinish
import Kernel.Proofs.ProcessFilesWriteLeafEffect
import Kernel.Proofs.ProcessFilesOpenEffectApplied
import Kernel.Proofs.ProcessFilesSeekEffect
import Kernel.Proofs.ProcessFileStatDispatch
import Kernel.Proofs.ProcessFilesChmodEffect
import Kernel.Proofs.ProcessFilesListEffect
import Kernel.Proofs.ProcessFilesRemoveEffect
import Kernel.Proofs.ProcessFilesRenameEffect
import Kernel.Proofs.ProcessPathSemanticsUnique

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FileHistory

open Kernel.Spec.Guarantees
open ProcessFiles

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem atCutsOfTables (cuts : ProcessSwitch.ImageCuts) (tables : Regular.UserTables) :
    AtCuts := by
  have answers : ∀ {w e sig b}, Booted pin w e b → ProcessSwitch.AnswerReturns w e sig b := by
    intro w e sig b _ j i ip result q x m l waiting ready jm ml cov next
    exact ProcessSwitch.ImageCuts.answerReturns cuts waiting ready jm ml cov next
  have images : ∀ {w e sig b}, Booted pin w e b → Exec.ImageReturns w e sig b := by
    intro w e sig b boot i j t m l x ready jm ml tm reads cov next
    exact ProcessSwitch.ChoiceVisits.execReturns (ProcessSwitch.ImageCuts.choice cuts)
      boot ready jm ml tm reads cov next
  have files : ∀ {w e sig b}, FileAtCall w e sig b := by
    intro w e sig b i j o u boot cov call held
    exact tables.files boot cov call held
  have links : ∀ {w e sig b}, LinksAtCall w e sig b := by
    intro w e sig b i j boot cov call
    exact (domainAtCall boot cov call).links
  have commit : Exec.Commit := Exec.commitStages ProcessOutside.Exec.loadBefore
    ProcessOutside.Exec.contextBefore ProcessOutside.Exec.cleanupBefore
    ProcessOutside.Exec.imageFiles ProcessOutside.Exec.releaseFiles
  have history : ExecHistory := Exec.history ProcessPath.plan Exec.validate commit
    ProcessFilePool.safeReply (@links) (@answers) (@images)
  refine atCuts (@answers) (@files) copyAtIssue ?_ ?_ ?_ ?_ ?_ ?_ (@mkdirEffectFor _) ?_ ?_ (@history)
  · intro w e sig b
    exact WriteLeaf.contract files WriteLeaf.blocksAtCalls
  · intro w e sig b i j t boot cov call nr num app
    exact openEffect ProcessPath.plan domainAtCall boot cov call nr num app
  · intro w e sig b i j t boot cov call nr num app
    exact seekEffect files boot cov call nr num app
  · intro w e sig b
    exact statHandler ProcessPath.plan arrivedSource links tables.directories
  · intro w e sig b
    exact chmodHandler ProcessPath.plan links
  · intro w e sig b
    exact listHandler domainAtCall files
  · intro w e sig b
    exact removeHandler ProcessPath.plan ProcessPath.unique domainAtCall
  intro w e sig b
  exact renameHandler ProcessPath.plan ProcessPath.unique domainAtCall

end Kernel.Proofs.Direct.FileHistory
