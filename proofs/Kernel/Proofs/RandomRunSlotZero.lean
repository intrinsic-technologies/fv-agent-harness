import Kernel.Proofs.RandomRunSlotReply
import Kernel.Proofs.UserCopyRunSlotBulk

namespace Kernel.Proofs.Direct.SlotModel.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.RandomRun (AtCopy Caller Answer capped)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {i : Fin 16} {x y : View}

theorem AtCopy.bulk (h : Direct.RandomRun.AtCopy x y) :
    UserCopy.Bulk.Caller true 0x123fe50 0x206cf1 y :=
  ⟨h.pc,h.sp,by slot_guard [],h.target,by decide⟩

end Kernel.Proofs.Direct.SlotModel.RandomRun
