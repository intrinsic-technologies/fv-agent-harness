import Kernel.Proofs.UserCopyCallerReplay
import Kernel.Proofs.UserCopyCallerSlotCost

namespace Kernel.Proofs.Direct.CopyGuard.Caller
open Lean Meta Elab Command CopyReplay
set_option autoImplicit false

def slotRules : NameMap Name :=
  let replacements : List (Name × Name) :=
    [(``Resume.PlanCost,``SlotCost),
     (``Resume.PlanCost.here,``SlotCost.here),
     (``Resume.PlanCost.bind,``SlotCost.bind),
     (``Resume.PlanCost.weaken,``SlotCost.weaken),
     (``Resume.PlanCost.map,``SlotCost.map),
     (``Resume.PlanCost.mapState,``SlotCost.mapState),
     (``Resume.PlanCost.recount,``SlotCost.recount),
     (``Resume.PlanCost.history,``SlotCost.history),
     (``SlotModel.Schedule.carry_prior,``SlotCost.carryPrior),
     (``SlotModel.SysTransition.costCarry,``SlotCost.costCarry),
     (``RunGuardCold.Cost.bindVariable,``SlotCost.bindVariable)]
  replacements.foldl (fun table rule => table.insert rule.1 rule.2) {}

elab "caller_plan " "[" rules:copyReplayRule,* "] " "in " roots:ident+ : command => do
  let mut table := slotRules
  for r in rules.getElems do
    let src := r.raw[0].getId
    let dst := r.raw[2].getId
    unless (← getEnv).contains src do throwError "Unknown caller source {src}"
    unless (← getEnv).contains dst do throwError "Unknown caller replacement {dst}"
    table := table.insert src dst
  let s : Substitution := ⟨`Kernel.Proofs.CopyTrack,table⟩
  liftTermElabM do
    discard <| (roots.forM fun r => visit s r.getId).run {}
    for r in roots do
      unless (s.lookup (← getEnv) r.getId).isSome do
        throwError "No slot plan produced for {r.getId}"

end Kernel.Proofs.Direct.CopyGuard.Caller
