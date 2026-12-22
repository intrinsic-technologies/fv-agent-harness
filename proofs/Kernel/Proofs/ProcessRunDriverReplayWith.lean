import Kernel.Proofs.ProcessRunDriverReplay

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.DriverReplay
open Lean Elab Command

def replayWith (env : Environment) (src tgt : Name) (extras : List Name) (e : Expr) : Expr :=
  let moved := e.replace fun t =>
    match t with
    | .const n us =>
      match extras.find? (fun x => x.isPrefixOf n && env.contains (n.replacePrefix x tgt)) with
      | some x => some (.const (n.replacePrefix x tgt) us)
      | none => none
    | _ => none
  replayIn env src tgt moved

elab "slot_driver_checked_from " src:ident tgt:ident id:ident " with " extras:ident* : command => do
  let env ← getEnv
  let srcName := src.getId
  let tgtName := tgt.getId
  let source := srcName ++ id.getId
  let name := tgtName ++ id.getId
  let some (.thmInfo d) := env.find? source | throwError "Expected a theorem at {source}"
  let more := extras.toList.map (·.getId)
  let type := replayWith env srcName tgtName more d.type
  let value := replayWith env srcName tgtName more d.value
  liftCoreM (addDecl (.thmDecl { name, type, value, levelParams := d.levelParams }))

end Kernel.Proofs.Direct.SlotModel.ProcessRun.DriverReplay
