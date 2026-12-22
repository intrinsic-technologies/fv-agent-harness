import Kernel.Proofs.UserCopyFsMark
import Kernel.Proofs.UserCopyPlainReplay
import Kernel.Proofs.VisitStatPathLocal
import Kernel.Proofs.VisitMkdirLocal
import Kernel.Proofs.VisitDescriptorPipe2PhysicalAnswer
import Kernel.Proofs.NicAdminChdirLocal

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath
open X86.Machine
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed (fromGuard)
set_option autoImplicit false

variable {n : Nat} {x : View} {Q : View → Prop}

theorem fileLeafU (proof : CopyGuard.Fs.Proof n x Q) :
    CopyGuard.LeafCert HistKeptF n x Q := by
  have sub : ∀ p, Widen HistKeptF p → SysTransition.Driver.Framed.Protected p := by
    rintro p ((hist|filt)|extra)
    · exact .inl (.inl hist)
    · exact .inr (.inr (.inr (.inr (.inr (.inr filt)))))
    rcases fromGuard extra with guard | words
    · exact .inl (.inl (.inl (.inl guard)))
    · exact .inr words
  exact Fcntl.Quiet.sites (fun _ _ site =>
    ⟨⟨⟨site.1.original,site.1.mxcsr⟩,site.1.skip⟩,site.2⟩) (proof.mono sub)

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

copy_plain_replay Kernel.Proofs.CopyFsReply [
  Kernel.Proofs.Direct.NetRun.Pid.Checked => Kernel.Proofs.Direct.CopyGuard.Fs.Mark,
  Kernel.Proofs.Direct.NetRun.Pid.stamp => Kernel.Proofs.Direct.CopyGuard.Fs.stamp,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof => Kernel.Proofs.Direct.CopyGuard.Fs.Proof,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.fileLeaf => Kernel.Proofs.Direct.CopyGuard.Fs.fileLeaf,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.fileLeafF => Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.fileLeafU
] in
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitStatPath.answerLeafL
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitStatPath.answerLeafF
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitMkdir.answerLeafF
  Kernel.Proofs.Direct.RunGuardCold.Fresh.DescriptorPhysical.answerPhysF
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitChdir.answerLeafFCwd
