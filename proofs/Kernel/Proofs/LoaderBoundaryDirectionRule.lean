import Lean
import Kernel.Proofs.LoaderBoundaryDirectionGuard

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
open Lean Elab Command X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

private def source := `Kernel.Proofs.Direct
private def dest := `Kernel.Proofs.Direct.LoaderBoundary.Direction
private def checked (n : Name) : Name :=
  if source.isPrefixOf n then n.replacePrefix source (dest ++ `Checked)
  else dest ++ `Local ++ n

private def families := [(`Cert,`Site),(`LoaderBoundary.Cert,`LoaderBoundary.Site)]

private def owned (n : Name) : Bool :=
  (source.isPrefixOf n && !dest.isPrefixOf n) || (`_private.Kernel.Proofs).isPrefixOf n

private def relevant (e : Expr) : Bool :=
  e.getUsedConstants.any fun n =>
    n == source ++ `NicExec.GuardCert ||
    families.any fun pair => n == source ++ pair.1 || n == source ++ pair.2

private def pcName (n : Name) := n.replacePrefix source `Kernel.Proofs.Registry.PC.Checked
private def stackSite (n : Name) : Bool :=
  n == `Kernel.Proofs.Registry.PC.Stack.SaveSites || n == `Kernel.Proofs.Registry.PC.Stack.PopSites

private def translated (env : Environment) (n : Name) (us : List Level) : Option Expr := do
  guard (owned n)
  if env.contains (checked n) then return mkConst (checked n) us
  if n == source ++ `UserCopy.SaveSites then return mkConst `Kernel.Proofs.Registry.PC.Stack.SaveSites
  if n == source ++ `UserCopy.PopSites then return mkConst `Kernel.Proofs.Registry.PC.Stack.PopSites
  if let some d := env.find? (pcName n) then
    if (d.type.getAppFn.constName?.any stackSite) then return mkConst (pcName n) us
  if (source ++ `NicExec.GuardCert).isPrefixOf n then
    let target := n.replacePrefix (source ++ `NicExec.GuardCert) (dest ++ `Guard)
    if env.contains target then return mkConst target us
  for (cert,site) in families do
    let marked := mkApp (mkConst ``Marked) (mkConst (source ++ site))
    if n == source ++ site then return mkApp (mkConst `Kernel.Proofs.Registry.PC.Site us) marked
    if (source ++ cert).isPrefixOf n then
      let target := n.replacePrefix (source ++ cert) `Kernel.Proofs.Registry.PC.Cert
      if env.contains target then return mkApp (mkConst target us) marked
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

private partial def stackProof (term type : Expr) : CommandElabM (Option Expr) := do
  if let .forallE name ty body bi := type then
    let some rest ← stackProof (mkApp (term.liftLooseBVars 0 1) (mkBVar 0)) body | return none
    return some (.lam name ty rest bi)
  unless type.isAppOfArity `Kernel.Proofs.Registry.PC.Site 3 do return none
  let #[family, pc, op] := type.getAppArgs | return none
  if op.hasLooseBVars then return none
  let df ← liftTermElabM <| directionProof op
  return some (mkApp5 (mkConst ``mark) family pc op term df)

private def siteProof (n : Name) (type : Expr) : CommandElabM (Option Expr) := do
  if let some d := (← getEnv).find? (pcName n) then
    if d.type.getUsedConstants.any stackSite then
      return ← stackProof (mkConst (pcName n)) d.type
  let .app (.app (.const name _) pc) op := type | return none
  unless families.any (fun pair => name == source ++ pair.2) do return none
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

elab "boundary_direction " id:ident : command => do
  let n := source ++ id.getId
  recheck n
  unless (← getEnv).contains (checked n) do
    throwError "Expected a loader certificate at {n}"

end Kernel.Proofs.Direct.LoaderBoundary.Direction
