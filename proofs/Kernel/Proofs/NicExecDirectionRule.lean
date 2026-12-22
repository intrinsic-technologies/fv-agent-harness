import Lean
import Kernel.Proofs.NicExecDirectionPath

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction.Mixed
open Lean Elab Command X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

private def source := `Kernel.Proofs.Direct
private def dest := `Kernel.Proofs.Direct.LoaderBoundary.Direction
private def checked (n : Name) : Name :=
  if source.isPrefixOf n then n.replacePrefix source (dest ++ `Checked)
  else dest ++ `Local ++ n

private def sites := [`Site,`FlowCert.DmaSite]
private def paths := [(`NicExec.GuardCert,`Guard),(`FlowCert.GuardPath,`GuardPath),
  (`FlowCert.SafeSite,`SafeSite)]

private def owned (n : Name) : Bool :=
  (source.isPrefixOf n && !dest.isPrefixOf n) || (`_private.Kernel.Proofs).isPrefixOf n

private def relevant (e : Expr) : Bool :=
  e.getUsedConstants.any fun n =>
    sites.any (fun t => n == source ++ t) || paths.any (fun p => n == source ++ p.1)

private def translated (env : Environment) (n : Name) (us : List Level) : Option Expr := do
  guard (owned n)
  if env.contains (checked n) then return mkConst (checked n) us
  if sites.any (fun t => n == source ++ t) then
    let marked := mkApp (mkConst ``Marked) (mkConst n)
    return mkApp (mkConst `Kernel.Proofs.Registry.PC.Site us) marked
  for (orig,new) in paths do
    if (source ++ orig).isPrefixOf n then
      let target := n.replacePrefix (source ++ orig) (dest ++ new)
      if env.contains target then return mkConst target us
  none

private def rewriteProof (env : Environment) (e : Expr) : Expr :=
  e.replace fun t => match t with
    | .const n us => translated env n us
    | _ => none

private def directionProof (op : Expr) : Term.TermElabM Expr := do
  let proof ← `(by
    intro x sample
    first | rfl | exact dfBit_store _ x.flags | exact dfBit_clearStatusFlags x.flags)
  let term ← Term.elabTermEnsuringType proof (mkApp (mkConst ``Preserves) op)
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars term

private def siteProof (n : Name) (type : Expr) : CommandElabM (Option Expr) := do
  let .app (.app (.const name _) pc) op := type | return none
  unless sites.any (fun t => name == source ++ t) do return none
  let test := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.false)
  let df ← liftTermElabM <| directionProof op
  return some (mkApp6 (mkConst ``stamp) (mkConst name) pc op (mkConst n) test df)

private partial def recheck (n : Name) : CommandElabM Unit := do
  let env ← getEnv
  if !owned n || (translated env n []).isSome then return
  let some (.thmInfo d) := env.find? n | return
  if !relevant d.type then return
  let leaf ← siteProof n d.type
  if leaf.isNone then
    for dep in d.value.getUsedConstants do
      if owned dep then recheck dep
  let env ← getEnv
  let type := rewriteProof env d.type
  let value := match leaf with
    | some p => p
    | none => rewriteProof env d.value
  try
    liftCoreM (addDecl (.thmDecl { name := checked n, type, value, levelParams := d.levelParams }))
  catch ex =>
    throwError "Direction check failed for {n}\n{ex.toMessageData}"

elab "nic_direction " id:ident : command => do
  let n := source ++ id.getId
  recheck n
  unless (← getEnv).contains (checked n) do
    throwError "Expected a mixed NIC certificate at {n}"

end Kernel.Proofs.Direct.LoaderBoundary.Direction.Mixed
