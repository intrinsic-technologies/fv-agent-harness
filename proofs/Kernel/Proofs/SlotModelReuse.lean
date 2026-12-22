import Lean

namespace Kernel.Proofs.Direct.SlotModel
open Lean Elab Command

private def directName := `Kernel.Proofs.Direct
private def slotName := `Kernel.Proofs.Direct.SlotModel

private def adaptName (env : Environment) (n : Name) : Name := Id.run do
  if n == `Kernel.Proofs.Direct.CpuInput then return `Kernel.Proofs.Direct.Schedule.Input
  if n == `Kernel.Proofs.Direct.Core then return `Kernel.Proofs.Direct.Schedule.SlotCore
  if n == `Kernel.Proofs.Direct.busDataModel then
    return `Kernel.Proofs.Direct.SlotModel.LeafMem.dataModel
  if n == `Kernel.Proofs.Direct.Write.allowed then return `Kernel.Proofs.Direct.SlotModel.Allowed
  if n == `Kernel.Proofs.Direct.Write.log then return `Kernel.Proofs.Direct.SlotModel.Allowed.log
  if n == `Kernel.Proofs.Direct.Write.keep then return `Kernel.Proofs.Direct.SlotModel.Allowed.keep
  if n == `Kernel.Proofs.Direct.Write.dest then return `Kernel.Proofs.Direct.SlotModel.Allowed.dest
  if let .str base fld := n then
    if base == directName then
      if fld.startsWith "instMemoryModel" then return `Kernel.Proofs.Direct.Schedule.SlotMem.memory
      if fld.startsWith "instStackModel" then return `Kernel.Proofs.Direct.SlotModel.LeafMem.stackModel
    if base == `Kernel.Proofs.Direct.CpuInput then
      let r := Name.str `Kernel.Proofs.Direct.Schedule.Input fld
      if ["armed", "code", "present", "mk"].contains fld then return r
    if base == `Kernel.Proofs.Direct.Core then
      let r := Name.str `Kernel.Proofs.Direct.Schedule.SlotCore fld
      if env.contains r then return r
  if directName.isPrefixOf n then
    let r := n.replacePrefix directName slotName
    if env.contains r then return r
  return n

private def adapt (env : Environment) (e : Expr) : Expr :=
  let changed := e.replace fun x =>
    match x with
    | .const n us =>
      let r := adaptName env n
      if r == n then none else some (.const r us)
    | _ => none
  changed.replace fun x =>
    match x with
    | .proj n i s =>
      let r := adaptName env n
      if r == n then none else some (.proj r i s)
    | _ => none

elab "slot_rule " id:ident : command => do
  let env ← getEnv
  let src := directName ++ id.getId
  let dst := slotName ++ id.getId
  let some (.thmInfo d) := env.find? src | throwError "Expected a theorem at {src}"
  let type := adapt env d.type
  let value := adapt env d.value
  liftCoreM (addDecl (.thmDecl { name := dst, type, value, levelParams := d.levelParams }))

end Kernel.Proofs.Direct.SlotModel
