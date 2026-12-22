import Kernel.Proofs.UserCopyCallerReplay
import Kernel.Proofs.UserCopyCallerOut
import Kernel.Proofs.UserCopyCallerWaitCode
import Kernel.Proofs.FamilyWait4SlotBody

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

abbrev SlotTrap (callerSlot : Fin 16) [Kernel.Proofs.NetworkConfig] := TrapCodeU (CopyGuard.Entry callerSlot)

theorem SlotTrap.bind {callerSlot : Fin 16} [cfg : Kernel.Proofs.NetworkConfig] :
    type_of% (@TrapCodeU.bind cfg (CopyGuard.Entry callerSlot)) :=
  @TrapCodeU.bind cfg (CopyGuard.Entry callerSlot)

theorem SlotTrap.mono {callerSlot : Fin 16} [cfg : Kernel.Proofs.NetworkConfig] :
    type_of% (@TrapCodeU.mono cfg (CopyGuard.Entry callerSlot)) :=
  @TrapCodeU.mono cfg (CopyGuard.Entry callerSlot)

theorem SlotTrap.weaken {callerSlot : Fin 16} [cfg : Kernel.Proofs.NetworkConfig] :
    type_of% (@TrapCodeU.weaken cfg (CopyGuard.Entry callerSlot)) :=
  @TrapCodeU.weaken cfg (CopyGuard.Entry callerSlot)

caller_track [
  Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyOutEntry =>
    Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.callerOutS,
  Kernel.Proofs.Direct.SlotModel.SysTransition.ATrackS.trapCodeSR =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.ATrackUS.trapCodeSR,
  Kernel.Proofs.Direct.SlotModel.SysTransition.stackCodeS =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.stackCodeUS,
  Kernel.Proofs.Direct.SlotModel.SysTransition.freeCodeS =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.freeCodeUS,
  Kernel.Proofs.Direct.SlotModel.SysTransition.TrapCodeX =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.SlotTrap,
  Kernel.Proofs.Direct.SlotModel.SysTransition.TrapCodeX.bind =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.SlotTrap.bind,
  Kernel.Proofs.Direct.SlotModel.SysTransition.TrapCodeX.mono =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.SlotTrap.mono,
  Kernel.Proofs.Direct.SlotModel.SysTransition.TrapCodeX.weaken =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.SlotTrap.weaken
] in
  Kernel.Proofs.Direct.SlotModel.SysTransition.waitBodySlot

end Kernel.Proofs.Direct.SlotModel.SysTransition
