import Kernel.Proofs.UserCopyCallerCost
import Kernel.Proofs.UserCopyReplay
import Kernel.Proofs.ScheduleRunRoundChoose
import Kernel.Proofs.SysTransitionRetryWriteTick

namespace Kernel.Proofs.Direct.CopyGuard.Caller
open Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
set_option autoImplicit false

theorem carryPrior {test : Test} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
    {b : PlatformState} {P : Check} {n : Nat} {Z : Resume.Post}
    (plan : PlanCost test e sig P n k b Z) (prior : UserRun.Prior sig k b) :
    PlanCost test e sig P n k b (fun j a => Z j a ∧ UserRun.Prior sig j a) :=
  SlotModel.Schedule.carry_prior plan prior

end Kernel.Proofs.Direct.CopyGuard.Caller

namespace Kernel.Proofs.CopyReplay
open Lean Elab Command
open Kernel.Proofs.Direct Kernel.Proofs.Direct.CopyGuard
set_option autoImplicit false

def callerCostRules : NameMap Name :=
  let replacements : List (Name × Name) :=
    [(``Resume.PlanCost,``Caller.PlanCost),
     (``Resume.PlanCost.here,``Caller.PlanCost.here),
     (``Resume.PlanCost.bind,``Caller.PlanCost.bind),
     (``Resume.PlanCost.weaken,``Caller.PlanCost.weaken),
     (``Resume.PlanCost.map,``Caller.PlanCost.map),
     (``Resume.PlanCost.mapState,``Caller.PlanCost.mapState),
     (``Resume.PlanCost.recount,``Caller.PlanCost.recount),
     (``Resume.PlanCost.history,``Caller.PlanCost.history),
     (``SlotModel.Schedule.carry_prior,``Caller.carryPrior),
     (``SlotModel.SysTransition.costCarry,``Caller.costCarry),
     (``RunGuardCold.Cost.bindVariable,``Caller.bindVariable)]
  replacements.foldl (fun table rule => table.insert rule.1 rule.2) {}

elab "caller_cost " "[" rules:copyReplayRule,* "] " "in " roots:ident+ : command => do
  let mut table := callerCostRules
  for r in rules.getElems do
    table := table.insert r.raw[0].getId r.raw[2].getId
  liftTermElabM do
    let type := mkConst ``Caller.Test
    Meta.withLocalDecl `test .implicit type fun x =>
      run ⟨`Kernel.Proofs.CopyPlan,table⟩ (roots.map (·.getId)) (some ⟨`test,type,x,{}⟩)

end Kernel.Proofs.CopyReplay
