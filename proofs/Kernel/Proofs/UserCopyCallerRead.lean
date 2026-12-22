import Kernel.Proofs.UserCopyCallerReplay
import Kernel.Proofs.UserCopyCallerOut
import Kernel.Proofs.SysTransitionReadTrapSlot

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec
set_option autoImplicit false

theorem StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Secure.keepX {n : Nat} {x : View} {Q : View → Prop} (path : StackCopy.SCertU n x Q) :
    StackCopy.SCertU n x fun y => Q y ∧ ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome := by
  induction path with
  | done h => exact .done ⟨h,fun _ hp => hp⟩
  | @issue _ z _ _ op site ip g safe tm _ ih =>
    refine .issue site ip g safe tm fun t => StackCopy.SCertU.bind (m := 0) (ih t) ?_
    rintro y ⟨post,keep⟩
    refine .done ⟨post,fun p hp => keep p ?_⟩
    change (peek ((op.eval z t).write.ram z.ram) p).isSome = true
    cases (op.eval z t).write with
    | none => exact hp
    | store a v => exact memStore_isSome _ _ _ _ hp

end Kernel.Proofs.Direct.SlotModel

caller_track [
  Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyOutEntry =>
    Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.callerOutS
] in
  Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Secure.sys_readTameC
  Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Secure0.sys_readTameC
