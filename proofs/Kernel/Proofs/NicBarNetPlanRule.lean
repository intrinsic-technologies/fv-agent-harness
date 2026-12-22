import Kernel.Proofs.NicBarNetPick
import Kernel.Proofs.NicBarNetReturn
import Kernel.Proofs.NicBarNetSwitch

namespace Kernel.Proofs.Direct.NetRun.VisitProof
open Lean Elab Command
set_option autoImplicit false

private def auditName (name : Name) : Name := Id.run do
  if name == ``Schedule.start_block_logged then return ``start_block_audited
  if name == ``Registry.PC.protect then return ``Audited
  if name == ``SlotModel.Selected.followLogged then return ``SlotModel.Selected.followAudited
  if name == ``SlotModel.Schedule.Changed.freshLogged then
    return `Kernel.Proofs.Direct.SlotModel.Schedule.Changed.freshAudited
  if (``Schedule.Logged).isPrefixOf name then
    return name.replacePrefix ``Schedule.Logged ``Audit
  if (``Registry.PC.Journal.Cert).isPrefixOf name then
    return name.replacePrefix ``Registry.PC.Journal.Cert ``Pick.Proof
  let src := `Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.Schedule
  if src.isPrefixOf name then return name.replacePrefix src `Kernel.Proofs.Direct.NetRun.Pick
  if (`Kernel.Proofs.Direct.Schedule).isPrefixOf name ||
      (`Kernel.Proofs.Direct.SlotModel.Schedule).isPrefixOf name then
    if let .str ns s := name then
      if s.endsWith "_logged" then return .str ns (s.replace "_logged" "_audited")
  return name

private def auditPlan (expr : Expr) : Expr :=
  expr.replace fun x => match x with
  | .const name us =>
    let next := auditName name
    if next == name then none else some (.const next us)
  | _ => none

elab "nicbar_net_plan " id:ident : command => do
  let name := `Kernel.Proofs.Direct ++ id.getId
  let env ← getEnv
  let some (.thmInfo d) := env.find? name | throwError "Expected scheduler plan at {name}"
  let dest := auditName name
  if dest == name then throwError "Expected a logged scheduler plan"
  let type := auditPlan d.type
  let value := auditPlan d.value
  liftCoreM (addDecl (.thmDecl { name := dest, type, value, levelParams := d.levelParams }))
end Kernel.Proofs.Direct.NetRun.VisitProof
