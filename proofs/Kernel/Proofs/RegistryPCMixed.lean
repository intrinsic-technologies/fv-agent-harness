import Kernel.Proofs.RegistryPCFlow
import Kernel.Proofs.RegistryPCPaging

namespace Kernel.Proofs.Registry.PC.Mixed
open Lean Elab Command
set_option autoImplicit false

private def source := `Kernel.Proofs.Direct
private def dest := `Kernel.Proofs.Registry.PC
private def checked (n : Name) : Name :=
  if source.isPrefixOf n then n.replacePrefix source (dest ++ `Checked)
  else dest ++ `Local ++ n

private def sites : List Name := [`Site,`SlotModel.Site,`FlowCert.DmaSite]
private def typed : List (Name × Name) := [(`Cert,`Site),(`SlotModel.Cert,`SlotModel.Site)]
private def paths : List (Name × Name) :=
  [(`NicExec.GuardCert,`Guard),(`FlowCert.SafeSite,`SafeSite),(`FlowCert.GuardPath,`GuardPath)]

private def relevant (n : Name) : Bool :=
  source.isPrefixOf n || (`_private.Kernel.Proofs).isPrefixOf n

private def mentions (e : Expr) : Bool :=
  e.getUsedConstants.any fun n =>
    sites.any (fun s => n == source ++ s) || typed.any (fun p => n == source ++ p.1) ||
    paths.any (fun p => n == source ++ p.1)

private def translateName (env : Environment) (n : Name) (us : List Level) : Option Expr := do
  guard (relevant n)
  if env.contains (checked n) then return mkConst (checked n) us
  if sites.any (fun s => n == source ++ s) then
    return mkApp (mkConst (dest ++ `Site) us) (mkConst n)
  for (orig,site) in typed do
    if (source ++ orig).isPrefixOf n then
      let t := n.replacePrefix (source ++ orig) (dest ++ `Cert)
      if env.contains t then return mkApp (mkConst t us) (mkConst (source ++ site))
  for (orig,new) in paths do
    if (source ++ orig).isPrefixOf n then
      let t := n.replacePrefix (source ++ orig) (dest ++ new)
      if env.contains t then return mkConst t us
  none

private def replaceConstants (env : Environment) (e : Expr) : Expr :=
  e.replace fun x => match x with
    | .const n us => translateName env n us
    | _ => none

private def concrete (name : Name) (type : Expr) : Option Expr := do
  let .app (.app (.const s _) pc) op := type | none
  guard (sites.any (fun t => s == source ++ t))
  let test := mkApp2 (mkConst `Eq.refl [.succ .zero]) (mkConst `Bool) (mkConst `Bool.false)
  return mkApp5 (mkConst (dest ++ `stamp)) (mkConst s) pc op (mkConst name) test

private partial def close (n : Name) : CoreM Unit := do
  let env ← getEnv
  if !relevant n || (translateName env n []).isSome then return
  let some (.thmInfo d) := env.find? n | return
  if !mentions d.type then return
  let leaf := concrete n d.type
  if leaf.isNone then
    for dep in d.value.getUsedConstants do
      if relevant dep then close dep
  let env ← getEnv
  let type := replaceConstants env d.type
  let value := match leaf with
    | some p => p
    | none => replaceConstants env d.value
  try
    addDecl (.thmDecl { name := checked n, type, value, levelParams := d.levelParams })
  catch ex =>
    throwError "PC check failed for {n}\n{ex.toMessageData}"

elab "registry_mixed " id:ident : command => do
  let n := source ++ id.getId
  liftCoreM (close n)
  unless (← getEnv).contains (checked n) do
    throwError "Expected an instruction certificate at {n}"

end Kernel.Proofs.Registry.PC.Mixed
