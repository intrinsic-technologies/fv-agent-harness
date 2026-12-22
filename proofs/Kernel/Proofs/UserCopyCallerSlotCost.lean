import Kernel.Proofs.UserCopyCallerHandler
import Kernel.Proofs.UserCopyCallerCostReplay

namespace Kernel.Proofs.Direct.CopyGuard.Caller
set_option autoImplicit false

abbrev SlotCost (callerSlot : Fin 16) := PlanCost (handler callerSlot)
abbrev SlotCost.here (callerSlot : Fin 16) := @PlanCost.here (handler callerSlot)
abbrev SlotCost.bind (callerSlot : Fin 16) := @PlanCost.bind (handler callerSlot)
abbrev SlotCost.map (callerSlot : Fin 16) := @PlanCost.map (handler callerSlot)
abbrev SlotCost.mapState (callerSlot : Fin 16) := @PlanCost.mapState (handler callerSlot)
abbrev SlotCost.weaken (callerSlot : Fin 16) := @PlanCost.weaken (handler callerSlot)
abbrev SlotCost.recount (callerSlot : Fin 16) := @PlanCost.recount (handler callerSlot)
abbrev SlotCost.history (callerSlot : Fin 16) := @PlanCost.history (handler callerSlot)
abbrev SlotCost.costCarry (callerSlot : Fin 16) := @Kernel.Proofs.Direct.CopyGuard.Caller.costCarry (handler callerSlot)
abbrev SlotCost.bindVariable (callerSlot : Fin 16) := @Kernel.Proofs.Direct.CopyGuard.Caller.bindVariable (handler callerSlot)
abbrev SlotCost.carryPrior (callerSlot : Fin 16) := @Kernel.Proofs.Direct.CopyGuard.Caller.carryPrior (handler callerSlot)

end Kernel.Proofs.Direct.CopyGuard.Caller
