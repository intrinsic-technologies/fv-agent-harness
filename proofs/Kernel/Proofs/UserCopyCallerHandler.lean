import Kernel.Proofs.UserCopyCaller
import Kernel.Proofs.UserCopyTrackFollowTrap
import Kernel.Proofs.UserCopySites

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard.Caller
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

def handler (i : Fin 16) : Test := fun e sig k a =>
  a.cpu.RIP ≠ KernelLinkMap.pinned.blockedRetryPc ∧ Site e sig k a i

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld} {D : Addr → Prop}
  {i : Fin 16} {H : PlatformState → Prop}

theorem certify
    (transfer : ∀ {k a x}, Entry i x → SlotModel.HighCert.Ready w e a →
      Direct.HighCert.Matches D x (view a) → Frame (Resume.StableByte w) x.ram a.cpu.external →
      H a → Site e sig k a i) :
    SlotModel.StackCopy.Certifies (handler i) (Entry i) H w D e sig := by
  constructor
  · intro k a off
    simp only [SlotModel.StackCopy.awayEntries,Bool.and_eq_true,bne_iff_ne] at off
    exact ⟨off.1.1.1,Site.other ⟨off.1.1.2,off.1.2,off.2⟩⟩
  · exact fun req ready same fr state skip => ⟨skip,transfer req ready same fr state⟩

end Kernel.Proofs.Direct.CopyGuard.Caller
