import Kernel.Proofs.FsRecoverySysCloseLookup
import Kernel.Proofs.FsSyscallReleaseAvoid
import Kernel.Proofs.RegistryPCJournalRule

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
registry_journal SlotModel.FsRecovery.SysClose.lookup
end Kernel.Proofs.Registry.PC.Journal

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxHeartbeats 300000

theorem ReleaseP.kept {U : Fin 4 → Prop} {p : Addr} (hp : ReleaseP U p) :
    Kernel.Proofs.Registry.PC.Journal.kept p := by
  rcases hp with role | ⟨q,_,win | row⟩
  · exact .inl role
  · have := q.isLt
    unfold Window at win
    exact .inr (.inr ⟨by omega,by omega⟩)
  · have := row.bounds
    exact .inr (.inr ⟨by omega,by omega⟩)

theorem ReleaseP.ofJournal {U : Fin 4 → Prop} {n : Nat} {x : View} {Q : View → Prop}
    (h : Kernel.Proofs.Registry.PC.Journal.Cert n x Q) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) n x Q :=
  h.mono fun _ hp => ReleaseP.kept hp

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
