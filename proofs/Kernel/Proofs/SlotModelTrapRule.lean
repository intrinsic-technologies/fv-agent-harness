import Lean

namespace Kernel.Proofs.Direct.SlotModel.Trap
open Lean Elab Command

private def origin := `Kernel.Proofs.Direct
private def target := `Kernel.Proofs.Direct.SlotModel.Trap

private def replacement (env : Environment) (n : Name) : Name := Id.run do
  if n == `Kernel.Proofs.Direct.Core then return `Kernel.Proofs.Direct.Schedule.SlotCore
  if n == `Kernel.Proofs.Direct.busDataModel then return `Kernel.Proofs.Direct.SlotModel.LeafMem.dataModel
  if n == `Kernel.Proofs.Direct.Write.allowed then return target ++ `Allowed
  if let .str base field := n then
    if base == origin then
      if field.startsWith "instMemoryModel" then return `Kernel.Proofs.Direct.Schedule.SlotMem.memory
      if field.startsWith "instStackModel" then return `Kernel.Proofs.Direct.SlotModel.LeafMem.stackModel
    if base == `Kernel.Proofs.Direct.Core then
      let t := Name.str `Kernel.Proofs.Direct.Schedule.SlotCore field
      if env.contains t then return t
    if base == `Kernel.Proofs.Direct.Write && ["log","keep","dest"].contains field then
      return Name.str (target ++ `Allowed) field
  if origin.isPrefixOf n then
    let t := n.replacePrefix origin target
    if env.contains t then return t
  return n

private def adapt (env : Environment) (e : Expr) : Expr :=
  let constants := e.replace fun x =>
    match x with
    | .const n us =>
      let t := replacement env n
      if t == n then none else some (.const t us)
    | _ => none
  constants.replace fun x =>
    match x with
    | .proj n i s =>
      let t := replacement env n
      if t == n then none else some (.proj t i s)
    | _ => none

elab "trap_rule " id:ident : command => do
  let env ← getEnv
  let src := origin ++ id.getId
  let some (.thmInfo d) := env.find? src | throwError "Expected a theorem at {src}"
  let name := target ++ id.getId
  let type := adapt env d.type
  let value := adapt env d.value
  liftCoreM (addDecl (.thmDecl { name, type, value, levelParams := d.levelParams }))

end Kernel.Proofs.Direct.SlotModel.Trap
