import Kernel.Proofs.NicAdminMacBaseRxCheck
import Kernel.Proofs.SlotCopyRest

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {w : InitialWorld}

theorem UserCopy.Bulk.copyInTameP (hw : valid w) (m : Ram) (i : Fin 16) (va len : Addr) :
    type_of% (UserCopy.Bulk.copyTameP hw m false i va len) :=
  UserCopy.Bulk.copyTameP hw m false i va len

theorem UserCopy.Bulk.copyOutRestTameP (hw : valid w) (m : Ram) (i : Fin 16) (va len : Addr) :
    type_of% (UserCopy.Bulk.copyRestTameP hw m true i va len) :=
  UserCopy.Bulk.copyRestTameP hw m true i va len

tamex_read SlotModel.StackCopy.UserCopy.Bulk.copyInTameP
tamex_read SlotModel.StackCopy.UserCopy.Bulk.copyOutRestTameP

theorem UserCopy.Bulk.copyInX (hw : valid w) (m : Ram) (i : Fin 16) (va len : Addr) :
    type_of% (Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyInTameP hw m i va len) :=
  Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyInTameP hw m i va len

theorem UserCopy.Bulk.copyOutX (hw : valid w) (m : Ram) (i : Fin 16) (va len : Addr) :
    type_of% (Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyOutRestTameP hw m i va len) :=
  Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyOutRestTameP hw m i va len

end Kernel.Proofs.Direct.SlotModel.StackCopy
