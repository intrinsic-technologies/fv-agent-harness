import Kernel.Proofs.FamilyExecDeniedQueue
import Kernel.Proofs.VisitExitQueue
import Kernel.Proofs.VisitPidQueue
import Kernel.Proofs.VisitRefusalQueue
import Kernel.Proofs.VisitReadFreshQueue
import Kernel.Proofs.VisitWriteQueue
import Kernel.Proofs.VisitVectorReadQueue
import Kernel.Proofs.VisitVectorWriteQueue
import Kernel.Proofs.VisitPollQueue
import Kernel.Proofs.VisitWaitQueue
import Kernel.Proofs.VisitFstatQueue
import Kernel.Proofs.VisitStatQueue
import Kernel.Proofs.VisitChmodQueue
import Kernel.Proofs.FamilyFilesDentsQueue
import Kernel.Proofs.VisitMkdirQueue
import Kernel.Proofs.FamilyPathsRemoveQueue
import Kernel.Proofs.FamilyVmRenameQueue
import Kernel.Proofs.VisitGetcwdQueue
import Kernel.Proofs.VisitDescriptorQueueRow
import Kernel.Proofs.VisitRandomQueue
import Kernel.Proofs.VisitClockQueue
import Kernel.Proofs.VisitCloseQueue
import Kernel.Proofs.VisitSeekQueue
import Kernel.Proofs.FamilyForkQueueRow
import Kernel.Proofs.SlotArchQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open RunGuardCold.Fresh
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

theorem queueFilesOfOpen (op : QueueRow (fun r _ _ _ => r = 4) AnswerStop) :
    QueueRow (fun r _ _ _ => r = 4 ∨ 7 ≤ r ∧ r ≤ 11) AnswerStop := by
  intro w e sig b k i n ip ent call h
  rcases h with nr | range
  · exact op ent call nr
  have cases : ∀ r : Nat, 7 ≤ r ∧ r ≤ 11 → r = 7 ∨ (r = 8 ∨ r = 9) ∨ r = 10 ∨ r = 11 := by
    intro r hr
    omega
  rcases cases _ range with nr | nr | nr | nr
  · exact SlotModel.FsRun.FamilyFiles.FstatVisit.fstatQueue ent call nr
  · exact SlotModel.FsRun.FamilyFiles.VisitStatQueue.statQueue ent call nr
  · exact SlotModel.FsRun.VisitChmod.chmodQueue ent call nr
  · exact SlotModel.FsRun.FamilyFiles.getdentsQueue ent call nr

theorem queuePaths :
    QueueRow (fun r _ _ _ => 12 ≤ r ∧ r ≤ 15) AnswerStop := by
  intro w e sig b k i n ip ent call h
  have cases : ∀ r : Nat, 12 ≤ r ∧ r ≤ 15 → r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by
    intro r hr
    omega
  rcases cases _ h with nr | nr | nr | nr
  · exact FamilyPaths.VisitMkdir.mkdirQueue ent call nr
  · exact FamilyPaths.rmdirQueue ent call nr
  · exact FamilyPaths.unlinkQueue ent call nr
  · exact FamilyPaths.VisitRename.renameQueue ent call nr

end Kernel.Proofs.Direct.NetRun.DenialVisit
