import Kernel.Proofs.UserCopyCallerReplay
import Kernel.Proofs.UserCopyCallerOut
import Kernel.Proofs.VisitRandomCallTrack

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
theorem _root_.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.HighCert.ATrackX.withPresent
    {P : View → Prop} {w : InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {n : Nat}
    {y : View} {Q : View → Prop}
    (run : ATrackUS P w C K D J n y Q) (p : Direct.Present y.ram) :
    ATrackUS P w C K D J n y (fun z => Q z ∧ Direct.Present z.ram) := by
  induction run with
  | done a => exact .done ⟨a,p⟩
  | @issue _ u _ _ op site pc guard st tm _ ih =>
    exact .issue site pc guard st tm fun sample => ih sample ((op.eval u sample).write.present p)
  | @memory _ u _ _ op site pub slot off pc guard log st tm _ ih =>
    exact .memory site pub slot off pc guard log st tm fun sample =>
      ih sample ((op.eval u sample).write.present p)

end Kernel.Proofs.Direct.SlotModel.HighCert

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

copyu_read SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.PhysX.Kernel.Proofs.Direct.SlotModel.StackCopy.PhysTrack.RandomRun.accessDenied

caller_track [
  Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyOutEntry =>
    Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.callerOutS
] in Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.HighCert.randomGrantedTrack
