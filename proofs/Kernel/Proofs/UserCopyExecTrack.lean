import Kernel.Proofs.UserCopyExecMagic
import Kernel.Proofs.FamilyExecSlotValidate
import Kernel.Proofs.UserCopyCallerRead
import Kernel.Proofs.UserCopyFsRule

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec
open Kernel.Proofs.Direct.ProcRecovery (effectBacked)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem StackCopyU.Local.Kernel.Proofs.Direct.ProcRecovery.Validate.scertPresentX
    {k : Nat} {x : View} {Q : View → Prop} (h : StackCopy.SCertU k x Q)
    (p : Direct.Present x.ram) :
    StackCopy.SCertU k x (fun y => Q y ∧ Direct.Present y.ram) := by
  induction h with
  | done q => exact .done ⟨q,p⟩
  | @issue _ u _ _ op site ip g safe tame _ ih =>
    exact .issue site ip g safe tame fun sample =>
      ih sample fun a ha => effectBacked u (op.eval u sample) a (p a ha)

copyu_read ProcRecovery.Validate.validateExecS

fs_handler [] in Kernel.Proofs.Direct.SlotModel.Selected.validatePhysS

end Kernel.Proofs.Direct.SlotModel
