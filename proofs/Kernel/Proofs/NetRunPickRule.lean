import Kernel.Proofs.NetRunPidRule
import Kernel.Proofs.ScheduleRunJournalSites

namespace Kernel.Proofs.Direct.NetRun.Pick
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

abbrev kept (p : Addr) := SlotModel.Schedule.Journal.records p ∨ BudgetBytes p
abbrev Proof := AvoidCert kept Pid.Checked

theorem keptInput (p : Addr) (hp : kept p) : Inputs p :=
  hp.elim (fun h => Registry.PC.Journal.kept_input h) BudgetBytes.input

theorem control {a : Addr} {v : BitVec 32} (hi : a.toNat + 4 ≤ 0x20d210) :
    Avoids kept (Write.store a v).journal := by
  have old := SlotModel.Schedule.Journal.control (v := v) hi
  refine .store old.1 ?_ (by omega)
  rintro p hw (record | counter)
  · have := SlotModel.Schedule.Journal.bounds record
    unfold Window at hw
    omega
  · unfold BudgetBytes Window at counter
    unfold Window at hw
    omega

theorem stack {a v : Addr} (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1240000) :
    Avoids kept (Write.store a v).journal := by
  have old := SlotModel.Schedule.Journal.stack (v := v) lo hi
  refine .store old.1 ?_ (by omega)
  rintro p hw (record | counter)
  · have := SlotModel.Schedule.Journal.bounds record
    unfold Window at hw
    omega
  · unfold BudgetBytes Window at counter
    unfold Window at hw
    omega

open Lean Elab Command
private def source := `Kernel.Proofs.Direct.SlotModel.Schedule.Journal
private def target := `Kernel.Proofs.Direct.NetRun.Pick

private def checkStores (expr : Expr) : Expr :=
  let extra := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.false)
  let sites := expr.replace fun x =>
    if x.isAppOfArity ``SlotModel.SysTransition.History.stamp 5 then
      some (mkApp (mkAppN (mkConst ``Pid.stamp) x.getAppArgs) extra)
    else none
  sites.replace fun x =>
    match x with
    | .const name us =>
      if name == ``SlotModel.SysTransition.History.Site then some (mkConst ``Pid.Checked)
      else if name == ``SlotModel.Schedule.Journal.records then some (mkConst ``kept)
      else if name == ``SlotModel.Schedule.Journal.Proof ||
              name == ``SlotModel.Schedule.Journal.control ||
              name == ``SlotModel.Schedule.Journal.stack then
        some (.const (name.replacePrefix source target) us)
      else none
    | _ => none

elab "net_pick_check " id:ident : command => do
  let env ← getEnv
  let src := source ++ id.getId
  let some (.thmInfo d) := env.find? src | throwError "Expected a scheduler proof at {src}"
  let name := target ++ id.getId
  let type := checkStores d.type
  let value := checkStores d.value
  liftCoreM (addDecl (.thmDecl { name, type, value, levelParams := d.levelParams }))
end Kernel.Proofs.Direct.NetRun.Pick
