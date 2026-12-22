import Kernel.Proofs.UserCopyFsMark
import Kernel.Proofs.UserCopyPlainReplay
import Kernel.Proofs.SlotClosePlan

namespace Kernel.Proofs.Direct.CopyGuard.Fs
open X86.Machine Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP)
set_option autoImplicit false
set_option maxRecDepth 8192

theorem framedRelease {U : Fin 4 → Prop} {n : Nat} {x : View} {Q : View → Prop}
    (h : Proof n x Q) : LeafCert (ReleaseP U) n x Q := by
  apply FsRecovery.SysClose.avoid_sites (h.mono fun p hp => ?_)
    fun _ _ site => ⟨⟨⟨site.1.original,site.1.mxcsr⟩,site.1.skip⟩,site.2⟩
  rcases hp with keep | passive
  · rcases ReleaseP.kept keep with role | files
    · exact .inl (.inl (.inl (.inl (.inr role))))
    · exact .inl (.inl (.inr files))
  rcases SysTransition.Driver.Framed.fromGuard passive with g | w
  · exact .inl (.inl (.inl (.inl g)))
  exact .inr w

end Kernel.Proofs.Direct.CopyGuard.Fs

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

copy_plain_replay Kernel.Proofs.CopyFdReply [
  Kernel.Proofs.Direct.NetRun.Pid.Checked => Kernel.Proofs.Direct.CopyGuard.Fs.Mark,
  Kernel.Proofs.Direct.NetRun.Pid.stamp => Kernel.Proofs.Direct.CopyGuard.Fs.stamp,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof =>
    Kernel.Proofs.Direct.CopyGuard.Fs.Proof,
  Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.framedRelease =>
    Kernel.Proofs.Direct.CopyGuard.Fs.framedRelease
] in Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.handlerLeaf
