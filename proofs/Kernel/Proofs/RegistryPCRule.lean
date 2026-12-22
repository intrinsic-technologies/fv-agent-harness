import Lean
import Kernel.Proofs.RegistryPC

namespace Kernel.Proofs.Registry.PC
open Lean Elab Command
set_option autoImplicit false

private def checked (n : Name) : Name :=
  if (`Kernel.Proofs.Direct).isPrefixOf n then
    n.replacePrefix `Kernel.Proofs.Direct `Kernel.Proofs.Registry.PC.Checked
  else `Kernel.Proofs.Registry.PC.Local ++ n

private def owned (n : Name) : Bool :=
  (`Kernel.Proofs.Direct).isPrefixOf n || (`_private.Kernel.Proofs).isPrefixOf n

private def directSite := `Kernel.Proofs.Direct.Site
private def slotSite := `Kernel.Proofs.Direct.SlotModel.Site
private def directCert := `Kernel.Proofs.Direct.Cert
private def slotCert := `Kernel.Proofs.Direct.SlotModel.Cert
private def guardCert := `Kernel.Proofs.Direct.NicExec.GuardCert

private def target (n : Name) : Bool :=
  [directSite,slotSite,directCert,slotCert,guardCert].contains n

private def renamed (env : Environment) (n : Name) (us : List Level) : Option Expr := do
  guard (owned n)
  if env.contains (checked n) then return mkConst (checked n) us
  if n == directSite || n == slotSite then
    return mkApp (mkConst `Kernel.Proofs.Registry.PC.Site us) (mkConst n)
  for (cert, site) in [(directCert,directSite),(slotCert,slotSite)] do
    if cert.isPrefixOf n then
      let name := n.replacePrefix cert `Kernel.Proofs.Registry.PC.Cert
      if env.contains name then return mkApp (mkConst name us) (mkConst site)
  if guardCert.isPrefixOf n then
    let name := n.replacePrefix guardCert `Kernel.Proofs.Registry.PC.Guard
    if env.contains name then return mkConst name us
  none

private def translate (env : Environment) (e : Expr) : Expr :=
  e.replace fun x => match x with
    | .const n us => renamed env n us
    | _ => none

private def stampProof (name : Name) (type : Expr) : Option Expr := do
  let .app (.app (.const s _) pc) op := type | none
  guard (s == directSite || s == slotSite)
  let test := mkApp2 (mkConst `Eq.refl [.succ .zero]) (mkConst `Bool) (mkConst `Bool.false)
  return mkApp5 (mkConst `Kernel.Proofs.Registry.PC.stamp) (mkConst s) pc op (mkConst name) test

private partial def certify (name : Name) : CoreM Unit := do
  let env ← getEnv
  if !owned name || (renamed env name []).isSome then return
  let some (.thmInfo d) := env.find? name | return
  if !d.type.getUsedConstants.any target then return
  let leaf := stampProof name d.type
  if leaf.isNone then
    for dep in d.value.getUsedConstants do
      if let some (.thmInfo a) := env.find? dep then
        if a.type.getUsedConstants.any target then certify dep
  let env ← getEnv
  let type := translate env d.type
  let value := match leaf with
    | some proof => proof
    | none => translate env d.value
  try
    addDecl (.thmDecl { name := checked name, type, value, levelParams := d.levelParams })
  catch ex =>
    throwError "Checking the boot PCs for {name} failed\n{ex.toMessageData}"

elab "registry_pc " id:ident : command => do
  let name := `Kernel.Proofs.Direct ++ id.getId
  liftCoreM (certify name)
  unless (← getEnv).contains (checked name) do
    throwError "Expected an instruction certificate at {name}"

end Kernel.Proofs.Registry.PC
