import Kernel.Proofs.FileHistory
import Kernel.Proofs.ProcessChildren
import Kernel.Proofs.ProcessFilesHandoff
import Kernel.Proofs.ProcessFilesRegularRead
import Kernel.Proofs.FileExec
import Kernel.Proofs.ProcessFileStatSpec
import Kernel.Proofs.ProcessFilesChmodSpec
import Kernel.Proofs.ProcessFilesList
import Kernel.Proofs.ProcessFilesOpenEffectSpec
import Kernel.Proofs.ProcessFilesRemove
import Kernel.Proofs.ProcessFilesRename
import Kernel.Proofs.ProcessFilesSeekEffectSpec
import Kernel.Proofs.ProcessFilesWriteLeaf
import Kernel.Proofs.ProcessForkHandler

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FileHistory

open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Guarantees
open ProcessFiles

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState}

private theorem forkEffect (copy : CopyAtIssue) : EffectFor w e sig b 22 := by
  intro i j t hb cov call number _ app
  exact forkApplied hb cov call number (copy hb (cov.mono app.order) call number) app

theorem atCuts
    (tail : ∀ {w e sig b}, Booted pin w e b → ProcessSwitch.AnswerReturns w e sig b)
    (typed : ∀ {w e sig b}, FileAtCall w e sig b)
    (copy : CopyAtIssue)
    (write : ∀ {w e sig b}, WriteLeaf.Contract w e sig b)
    (openFile : ∀ {w e sig b}, OpenEffect w e sig b)
    (seek : ∀ {w e sig b}, SeekEffect w e sig b)
    (stat : ∀ {w e sig b}, StatHandler w e sig b)
    (chmod : ∀ {w e sig b}, Chmod w e sig b)
    (listDir : ∀ {w e sig b}, ListHandler w e sig b)
    (mkdir : ∀ {w e sig b}, EffectFor w e sig b 12)
    (unlink : ∀ {w e sig b}, RemoveHandler w e sig b)
    (renameFile : ∀ {w e sig b}, RenameContract w e sig b)
    (exec : ExecHistory) : AtCuts := by
  apply ofHandlers
  intro w e sig b boot x i number
  have returns : ProcessSwitch.AnswerReturns w e sig b := tail boot
  obtain ⟨writeEffect,writeReply⟩ := @write w e sig b
  obtain ⟨statEffect,statReply⟩ := @stat w e sig b
  obtain ⟨chmodEffect,chmodReply⟩ := @chmod w e sig b
  obtain ⟨listEffect,listReply⟩ := @listDir w e sig b
  obtain ⟨unlinkEffect,unlinkReply⟩ := @unlink w e sig b
  obtain ⟨renameEffect,renameReply⟩ := @renameFile w e sig b
  exact select
    (.ofWords returns (readEffect (FileAtCall.regular typed)) readWords)
    (.ofWords returns writeEffect writeReply)
    (.ofWords returns openFile openWords)
    (.ofWords returns closeEffect closeWords)
    (.ofWords returns seek seekWords)
    (.ofWords returns statEffect statReply)
    (.ofWords returns chmodEffect chmodReply)
    (.ofWords returns listEffect listReply)
    (.ofWords returns mkdir mkdirWords)
    (.ofWords returns unlinkEffect unlinkReply)
    (.ofWords returns renameEffect renameReply)
    (.ofWords returns (forkEffect copy) forkWordsFor)
    (@exec w e sig b)
    (.ofWords returns dupEffect dupWords)
    number

end Kernel.Proofs.Direct.FileHistory
