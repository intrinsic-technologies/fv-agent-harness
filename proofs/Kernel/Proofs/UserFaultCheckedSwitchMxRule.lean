import Lean
import Kernel.Proofs.RegistryPCMx
import Kernel.Proofs.SlotModelRetrySafe

namespace Kernel.Proofs.Registry.PC.RetryMx
open Lean Elab Command
set_option autoImplicit false

abbrev Proof := Direct.LoaderBoundary.AvoidCert Direct.SlotModel.SysTransition.RetryBytes
  (PC.Site PC.Mx.Fixed)

private def checked (n : Name) : Name :=
  if (`Kernel.Proofs.Direct).isPrefixOf n then
    n.replacePrefix `Kernel.Proofs.Direct `Kernel.Proofs.Registry.PC.RetryMx.Checked
  else `Kernel.Proofs.Registry.PC.RetryMx.Local ++ n

private def owned (n : Name) : Bool :=
  (`Kernel.Proofs.Direct).isPrefixOf n || (`_private.Kernel.Proofs).isPrefixOf n

private def slotSite := `Kernel.Proofs.Direct.SlotModel.Site
private def retryProof := `Kernel.Proofs.Direct.SlotModel.SysTransition.RetrySafe.Proof

private def target (n : Name) : Bool := n == slotSite || n == retryProof

private partial def reaches (env : Environment) (seen : List Name) (n : Name) : Bool :=
  if target n then true
  else if seen.contains n || !owned n then false
  else match env.find? n with
    | some (.defnInfo d) =>
      (d.type.getUsedConstants ++ d.value.getUsedConstants).any (reaches env (n :: seen))
    | _ => false

private def renamed (env : Environment) (n : Name) (us : List Level) : Option Expr := do
  guard (owned n)
  if let .str _ key := n then
    guard (!key.startsWith "_proof_")
  if env.contains (checked n) then return mkConst (checked n) us
  if n == slotSite then
    return mkApp (mkConst `Kernel.Proofs.Registry.PC.Site us) (mkConst `Kernel.Proofs.Registry.PC.Mx.Fixed)
  if n == retryProof then
    return mkConst `Kernel.Proofs.Registry.PC.RetryMx.Proof us
  none

private def translate (env : Environment) (e : Expr) : Expr :=
  e.replace fun x => match x with
    | .const n us => renamed env n us
    | _ => none

private def stampProof (name : Name) (type : Expr) : Option Expr := do
  let .app (.app (.const s _) pc) op := type | none
  guard (s == slotSite)
  let test := mkApp2 (mkConst `Eq.refl [.succ .zero]) (mkConst `Bool) (mkConst `Bool.false)
  return mkApp5 (mkConst `Kernel.Proofs.Registry.PC.Mx.mark) pc op (mkConst name) test
    (mkConst `Kernel.Proofs.Registry.PC.Mx.unchanged)

private partial def certify (name : Name) : CoreM Unit := do
  let env ← getEnv
  if !owned name || (renamed env name []).isSome then return
  match env.find? name with
  | some (.defnInfo d) =>
    if !reaches env [] name || target name then return
    for dep in d.type.getUsedConstants ++ d.value.getUsedConstants do
      certify dep
    let env ← getEnv
    let dv : DefinitionVal := { d with
      name := checked name
      type := translate env d.type
      value := translate env d.value
      all := [checked name] }
    try
      addDecl (.defnDecl dv)
    catch ex =>
      throwError "Stamping the retry dispatcher for {name} failed\n{ex.toMessageData}"
  | some (.thmInfo d) =>
    if !d.type.getUsedConstants.any (reaches env []) then return
    let leaf := stampProof name d.type
    for dep in d.type.getUsedConstants do
      certify dep
    if leaf.isNone then
      for dep in d.value.getUsedConstants do
        if let some (.thmInfo a) := env.find? dep then
          if a.type.getUsedConstants.any (reaches env []) then certify dep
        else certify dep
    let env ← getEnv
    let type := translate env d.type
    let value := match leaf with
      | some proof => proof
      | none => translate env d.value
    try
      addDecl (.thmDecl { name := checked name, type, value, levelParams := d.levelParams })
    catch ex =>
      throwError "Stamping the retry dispatcher for {name} failed\n{ex.toMessageData}"
  | _ => return

elab "retry_mx " id:ident : command => do
  let name := `Kernel.Proofs.Direct ++ id.getId
  liftCoreM (certify name)
  unless (← getEnv).contains (checked name) do
    throwError "Expected a dispatcher certificate at {name}"

end Kernel.Proofs.Registry.PC.RetryMx
