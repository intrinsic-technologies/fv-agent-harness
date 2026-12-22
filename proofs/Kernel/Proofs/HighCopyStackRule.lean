import Lean
import Kernel.Proofs.HighCopyStackCert

namespace Kernel.Proofs.Direct.SlotModel.StackOnly
open Lean Elab Command

private def slot := `Kernel.Proofs.Direct.SlotModel
private def stack := `Kernel.Proofs.Direct.SlotModel.StackOnly

private def replacement (env : Environment) (name : Name) : Name := Id.run do
  if slot.isPrefixOf name then
    let dst := name.replacePrefix slot stack
    if env.contains dst then return dst
  return name

private def stepWithStack (term : Expr) : Option Expr := do
  guard (term.isAppOfArity `Kernel.Proofs.Direct.SlotModel.Cert.issue 5)
  let args := term.getAppArgs
  let op := args[4]!
  let rule := match op.getAppFn.constName? with
    | some `Kernel.Proofs.Direct.SlotModel.StackOnly.Form.push => some ``Cert.push
    | some `Kernel.Proofs.Direct.SlotModel.StackOnly.Form.pushX => some ``Cert.pushX
    | some `Kernel.Proofs.Direct.SlotModel.StackOnly.Form.call => some ``Cert.callStep
    | some `Kernel.Proofs.Direct.SlotModel.StackOnly.Form.storeImm => some ``Cert.storeImm
    | some `Kernel.Proofs.Direct.SlotModel.StackOnly.Form.store32 => some ``Cert.store32
    | some `Kernel.Proofs.Direct.SlotModel.StackOnly.Form.store64 => some ``Cert.store64
    | _ => none
  match rule with
  | some name => return mkAppN (mkConst name) (args.extract 0 4 ++ op.getAppArgs)
  | none =>
    let silent := mkLambda `sample .default (mkConst ``Sample) (mkConst ``True.intro)
    return mkApp (mkAppN (mkConst ``Cert.silent) args) silent

private def adapt (env : Environment) (e : Expr) : Expr :=
  let names := e.replace fun x =>
    if x.isAppOfArity `Kernel.Proofs.Direct.SlotModel.Site 2 then some x else
    match x with
    | .const n us =>
      let r := replacement env n
      if r == n then none else some (.const r us)
    | _ => none
  let fields := names.replace fun x =>
    match x with
    | .proj n i s =>
      let r := replacement env n
      if r == n then none else some (.proj r i s)
    | _ => none
  fields.replace stepWithStack

elab "highcopy_stack_rule " id:ident : command => do
  let env ← getEnv
  let src := slot ++ id.getId
  let dst := stack ++ id.getId
  let some (.thmInfo d) := env.find? src | throwError "Expected a theorem at {src}"
  let type := adapt env d.type
  let value := adapt env d.value
  liftCoreM (addDecl (.thmDecl { name := dst, type, value, levelParams := d.levelParams }))

end Kernel.Proofs.Direct.SlotModel.StackOnly
