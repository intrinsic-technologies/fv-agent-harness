import Kernel.Proofs.AssemblyVisitPrefix
import Kernel.Proofs.ProcessRunKillFramed
import Kernel.Proofs.FsSyscallCloseRoute

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem framedRelease {U : Fin 4 → Prop} {n : Nat} {x : View} {Q : View → Prop}
    (h : SysTransition.Driver.Framed.Safe.Proof n x Q) :
    LeafCert (ReleaseP U) n x Q := by
  apply avoid_sites (h.mono fun p hp => ?_)
    fun _ _ site => ⟨⟨⟨site.1.original,site.1.mxcsr⟩,site.1.skip⟩,site.2⟩
  rcases hp with keep | passive
  · rcases ReleaseP.kept keep with role | files
    · exact .inl (.inl (.inl (.inl (.inr role))))
    · exact .inl (.inl (.inr files))
  rcases SysTransition.Driver.Framed.fromGuard passive with g | w
  · exact .inl (.inl (.inl (.inl g)))
  exact .inr w

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
