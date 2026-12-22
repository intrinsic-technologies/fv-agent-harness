import Kernel.Proofs.FlowCertTransportEarlyPages

namespace Kernel.Proofs.Direct.NetRun.Early.PathRule
open Lean Elab Command

set_option autoImplicit false
set_option maxRecDepth 16384

private def early := `Kernel.Proofs.Direct.NetRun.Early
private def direction := `Kernel.Proofs.Direct.LoaderBoundary.Direction
private def guard := direction ++ `Guard
private def site := `Kernel.Proofs.Registry.PC.Site
private def checked := direction ++ `Checked
private def path := direction ++ `GuardPath
private def safe := direction ++ `SafeSite

private def target (c : Name) : Name :=
  if path.isPrefixOf c then c.replacePrefix direction early
  else if safe.isPrefixOf c then c.replacePrefix direction early
  else if c == `Kernel.Proofs.Direct.FlowCert.SafeLog then early ++ `Journal
  else if site.isPrefixOf c then c.replacePrefix site (early ++ `Site)
  else if guard.isPrefixOf c then c.replacePrefix guard (early ++ `DirGuard)
  else if c == checked ++ `FlowCert.GuardPath.noStore then early ++ `GuardPath.noStore
  else if c == checked ++ `FlowCert.GuardPath.iterate then early ++ `GuardPath.iterate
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
  if names.contains path || names.contains safe then
    for dep in d.value.getUsedConstants do
      if direction.isPrefixOf dep then certify dep
    let env ← getEnv
    let decl : TheoremVal := {
      name := target c
      levelParams := d.levelParams
      type := convert env d.type
      value := convert env d.value }
    try
      liftCoreM (addDecl (.thmDecl decl))
    catch ex => throwError "Mixed path {c} failed\n{ex.toMessageData}"
  else if names.contains guard || names.contains site then
    let id := mkIdent c
    elabCommand (← `(command| early_guard_full $id:ident))

elab "kept_path " id:ident : command => do
  let c := checked ++ id.getId
  certify c
  unless (← getEnv).contains (target c) do
    throwError "No checked mixed path for {c}"

end Kernel.Proofs.Direct.NetRun.Early.PathRule
