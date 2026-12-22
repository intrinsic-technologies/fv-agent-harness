import Kernel.Proofs.FlowCertTransportEarlyHighMap
import Kernel.Proofs.FlowCertTransportEarlyHighCopy
import Kernel.Proofs.NetRunRoleMap

namespace Kernel.Proofs.Direct.NetRun.Early.HighRule
open Lean Elab Command

set_option autoImplicit false
set_option maxRecDepth 16384

private def early := `Kernel.Proofs.Direct.NetRun.Early
private def direction := `Kernel.Proofs.Direct.LoaderBoundary.Direction
private def guard := direction ++ `Guard
private def site := `Kernel.Proofs.Registry.PC.Site

private def high := `Kernel.Proofs.Registry.PC.High.Guard

private def target (c : Name) : Name :=
  if high.isPrefixOf c then c.replacePrefix high (early ++ `High.Guard)
  else if guard.isPrefixOf c then c.replacePrefix guard (early ++ `DirGuard)
  else if site.isPrefixOf c then c.replacePrefix site (early ++ `Site)
  else early ++ `Local ++ c

private def convert (env : Environment) (t : Expr) : Expr :=
  t.replace fun e => match e with
    | .const c us => if env.contains (target c) then some (.const (target c) us) else none
    | _ => none

private partial def certify (c : Name) : CommandElabM Unit := do
  let env ← getEnv
  if env.contains (target c) then return
  let some (.thmInfo d) := env.find? c | return
  let names := d.type.getUsedConstants
  if names.contains high then
    for dep in d.value.getUsedConstants do
      certify dep
    let env ← getEnv
    let decl : TheoremVal := {
      name := target c
      levelParams := d.levelParams
      type := convert env d.type
      value := convert env d.value }
    try
      liftCoreM (addDecl (.thmDecl decl))
    catch ex => throwError "High loader path {c} failed\n{ex.toMessageData}"
  else if names.contains guard || names.contains site then
    let id := mkIdent c
    elabCommand (← `(command| early_guard_full $id:ident))

elab "kept_high " id:ident : command => do
  let c := id.getId
  certify c
  unless (← getEnv).contains (target c) do
    throwError "No checked loader path for {c}"
end Kernel.Proofs.Direct.NetRun.Early.HighRule
