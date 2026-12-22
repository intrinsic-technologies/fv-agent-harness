import Lean
import Kernel.Proofs.UserCopyBoundedCert

namespace Kernel.Proofs.Direct.SlotModel.Bounded
open Lean Meta Elab Command X86.Machine
set_option autoImplicit false

private def slot := `Kernel.Proofs.Direct.SlotModel
private def dest := `Kernel.Proofs.Direct.SlotModel.Bounded

private def replacement (env : Environment) (mode name : Name) : Name := Id.run do
  if mode == `readOnly && (``SlotModel.Workspace).isPrefixOf name then return name
  if mode == `wide then
    if name == ``SlotModel.Workspace then return ``Wide
    if name == ``SlotModel.Workspace.input then return ``Wide.input
  if slot.isPrefixOf name then
    let dst := name.replacePrefix slot dest

    if let some d := env.find? dst then
      if let .forallE _ (.forallE ..) _ _ := d.type then return dst
  return name

private def reissue (w term : Expr) : Option Expr := do
  guard (term.isAppOfArity ``SlotModel.Cert.issue 5)
  let args := term.getAppArgs
  let op := args[4]!
  let rule := match op.getAppFn.constName? with
    | some ``Form.push => some ``Cert.push
    | some ``Form.pushX => some ``Cert.pushX
    | some ``Form.call => some ``Cert.callStep
    | some ``Form.storeImm => some ``Cert.storeImm
    | some ``Form.store8 => some ``Cert.store8
    | some ``Form.store32 => some ``Cert.store32
    | some ``Form.store64 => some ``Cert.store64
    | _ => none
  match rule with
  | some name =>
    return mkAppN (mkApp (mkConst name) w) (args.extract 0 4 ++ op.getAppArgs.extract 1 op.getAppNumArgs)
  | none =>
    let silent := mkLambda `sample .default (mkConst ``Sample) (mkConst ``True.intro)
    return mkApp (mkAppN (mkApp (mkConst ``Cert.silent) w) args) silent

private def prologue (w term : Expr) : Option Expr := do
  let sub := term.isAppOfArity ``Inside.sub 7
  guard (sub || term.isAppOfArity ``Inside 3)
  let args := term.getAppArgs
  guard (args[0]!.isAppOf ``Workspace)
  let len := args[2]!
  let lit := if len.isAppOfArity ``OfNat.ofNat 3 then len.getAppArgs[1]! else len
  guard (lit == mkRawNatLit 56 || lit == mkRawNatLit 64 || lit == mkRawNatLit 80)
  if sub then
    return mkAppN (mkApp (mkConst ``Wide.sub) w) (args.extract 1 7 ++ #[mkConst ``belowWord])
  return mkApp3 (mkConst ``Inside) (mkApp (mkConst ``Wide) w) args[1]! len

private def adapt (env : Environment) (mode : Name) (w e : Expr) : Expr :=
  let names := e.replace fun x =>
    if x.isAppOfArity ``SlotModel.Site 2 then some x else
    match x with
    | .const n us =>
      let r := replacement env mode n
      if r == n then none else some (mkApp (.const r us) w)
    | _ => none
  let fields := names.replace fun x =>
    match x with
    | .proj n i s =>
      let r := replacement env mode n
      if r == n then none else some (.proj r i s)
    | _ => none
  let steps := fields.replace (reissue w)
  if mode == `stores then steps.replace (prologue w) else steps

abbrev Room (W : Addr → Prop) (sp : Addr) := Inside (Workspace W) (sp-8) 8

private def supplyRoom (w ty val : Expr) : MetaM (Expr × Expr) := do
  Meta.forallTelescope ty fun xs body => do
    let proof := val.beta xs
    let isArea := fun (e : Expr) =>
      e.isAppOfArity `Kernel.Proofs.Direct.SlotModel.UserMap.Lookup.stack 6 ||
      e.isAppOfArity `Kernel.Proofs.Direct.SlotModel.UserCopy.CallData.area 4
    let some area := proof.find? isArea | throwError "No use of a stack word in lookup"
    let sp := if area.getAppNumArgs == 6 then area.getAppArgs[2]! else area.getAppArgs[1]!
    if sp.hasLooseBVars then throwError "Stack pointer is local to lookup"
    Meta.withLocalDeclD `room (mkApp2 (mkConst ``Room) w sp) fun h => do
      let result := proof.replace fun e => if isArea e then some h else none
      return (← mkForallFVars (xs.push h) body, ← mkLambdaFVars (xs.push h) result)

elab "bounded_copy_rule " id:ident " using " mode:ident : command => do
  let env ← getEnv
  let src := slot ++ id.getId
  let dst := dest ++ id.getId
  let some (.thmInfo d) := env.find? src | throwError "Expected a theorem at {src}"
  liftTermElabM do
    let dom ← instantiateMVars (← Term.elabType (← `(Addr → Prop)))
    Meta.withLocalDecl `W .implicit dom fun w => do
      let ty := adapt env mode.getId w d.type
      let val := adapt env mode.getId w d.value
      let (ty, val) ← if mode.getId == `room then supplyRoom w ty val else pure (ty, val)
      let type := mkForall `W .implicit dom (ty.abstract #[w])
      let value := mkLambda `W .implicit dom (val.abstract #[w])
      addDecl (.thmDecl { name := dst, type, value, levelParams := d.levelParams })

end Kernel.Proofs.Direct.SlotModel.Bounded
