import Kernel.Proofs.UserCopyFsStatRows
import Kernel.Proofs.UserCopyFsStat
import Kernel.Proofs.UserCopyFsGetcwd

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem statQueue :
    QueueRow (fun r _ _ _ => r = 8 ∨ r = 9) Assembly.Slice.AnswerStop :=
  Stat.statOf fun src call pre ent hist fresh hd mt entry pc rd kc hm =>
    Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.vStatBodyL
      src call pre ent hist fresh hd mt entry pc rd kc hm

theorem fstatQueue :
    QueueRow (fun r _ _ _ => r = 7) Assembly.Slice.AnswerStop :=
  Stat.fstatOf fun fd handler pc kc hm =>
    Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.fstatBodyF
      fd handler pc kc hm

theorem getcwdQueue :
    QueueRow (fun r _ _ _ => r = 17) Assembly.Slice.AnswerStop :=
  Stat.cwdOf fun src call pre ent hist rd kc kp hm fresh hd mt =>
    Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.VisitGetcwd.bodyFilter
      src call pre ent hist rd kc kp hm fresh hd mt

end Kernel.Proofs.Direct.CopyGuard
