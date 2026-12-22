import Lean

namespace Kernel.Proofs.Direct.IngressFilter.Timed
open Lean Elab Command

private def baseName := `Kernel.Proofs.Direct.IngressFilter
private def timedName := `Kernel.Proofs.Direct.IngressFilter.Timed

private def adaptName (env : Environment) (n : Name) : Name := Id.run do
  if n == `Kernel.Proofs.Direct.SlotModel.Site then return timedName ++ `Site
  let slot := `Kernel.Proofs.Direct.SlotModel.IngressFilter
  if slot.isPrefixOf n || baseName.isPrefixOf n then
    let root := if slot.isPrefixOf n then slot else baseName
    let m := n.replacePrefix root timedName
    if env.contains m then return m
  return n

private def adapt (env : Environment) (e : Expr) : Expr :=
  e.replace fun x =>
    match x with
    | .const n us =>
      let r := adaptName env n
      if r == n then none else some (.const r us)
    | _ => none

elab "timed_rule " id:ident : command => do
  let env ← getEnv
  let src := baseName ++ id.getId
  let dst := timedName ++ id.getId
  let some (.thmInfo d) := env.find? src | throwError "Expected a theorem at {src}"
  let type := adapt env d.type
  let value := adapt env d.value
  liftCoreM (addDecl (.thmDecl { name := dst, type, value, levelParams := d.levelParams }))

end Kernel.Proofs.Direct.IngressFilter.Timed
