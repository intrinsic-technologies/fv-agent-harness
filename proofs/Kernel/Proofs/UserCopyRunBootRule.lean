import Lean
import Kernel.Proofs.UserCopyRunBootStack
import Kernel.Proofs.UserCopyRunSuccess

namespace Kernel.Proofs.Direct.UserCopy.Boot
open NicExec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem Rules.bind {x : View} {Q R : View → Prop} {n m : Nat}
    (h : GuardCert n x Q) (next : ∀ y, Q y → GuardCert m y R) : GuardCert (n+m) x R :=
  h.bind next

open Lean Elab Command

private def targetName (n : Name) : Name :=
  if n == ``Direct.Cert then ``GuardCert
  else if n == ``Direct.Cert.done then ``GuardCert.done
  else if (``Direct.Cert).isPrefixOf n then
    n.replacePrefix ``Direct.Cert `Kernel.Proofs.Direct.UserCopy.Boot.Rules
  else if (`Kernel.Proofs.Direct.UserCopy).isPrefixOf n then
    n.replacePrefix `Kernel.Proofs.Direct.UserCopy `Kernel.Proofs.Direct.UserCopy.Boot
  else if (`Kernel.Proofs.Direct.UserMap).isPrefixOf n then
    n.replacePrefix `Kernel.Proofs.Direct.UserMap `Kernel.Proofs.Direct.UserCopy.Boot.Map
  else `Kernel.Proofs.Direct.UserCopy.Boot.Local ++ n

private def replay (env : Environment) (e : Expr) : Expr :=
  let steps := e.replace fun t =>
    if t.isAppOfArity ``Direct.Cert.issue 8 then
      let safe := mkLambda `sample .default (mkConst ``Sample) (mkConst ``SafeJournal.nil)
      some (mkApp (mkAppN (mkConst ``GuardCert.issue) t.getAppArgs) safe)
    else none
  steps.replace fun t => match t with
    | .const n us =>
      if env.contains (targetName n) then some (mkConst (targetName n) us) else none
    | _ => none

private partial def recheck (n : Name) : CoreM Unit := do
  let env ← getEnv
  if env.contains (targetName n) then return
  let some (.thmInfo d) := env.find? n | return
  unless d.type.getUsedConstants.contains ``Direct.Cert do return
  for dep in d.value.getUsedConstants do
    if (`Kernel.Proofs.Direct).isPrefixOf dep || (`_private.Kernel.Proofs).isPrefixOf dep then
      recheck dep
  let env ← getEnv
  try
    let type := replay env d.type
    let value := replay env d.value
    addDecl (.thmDecl { name := targetName n, type, value, levelParams := d.levelParams })
  catch ex =>
    throwError "Boot journal check failed for {n}\n{ex.toMessageData}"

elab "usercopy_read " id:ident : command => do
  let n := `Kernel.Proofs.Direct ++ id.getId
  liftCoreM (recheck n)
  unless (← getEnv).contains (targetName n) do
    throwError "Expected a copy certificate at {n}"

end Kernel.Proofs.Direct.UserCopy.Boot
