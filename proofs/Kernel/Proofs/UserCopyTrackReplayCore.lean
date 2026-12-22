import Kernel.Proofs.UserCopyTrack

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open Lean Meta Elab Command
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def uRoot (n : Name) := `Kernel.Proofs.Direct.SlotModel.StackCopyU.Local ++ n

private def uFamilies : List (Name × Name) :=
  [(``SCertX,``SCertU),(``HighCert.ATrackX,``HighCert.ATrackUX),
   (``HighCert.ATrackC,``HighCert.ATrackUC),(``HighCert.ATrackS,``HighCert.ATrackUS)]

private def predType : Expr := mkForall .anonymous .default (mkConst ``View) (mkSort Level.zero)

def uTarget (env : Environment) (n : Name) : Option (Name × Bool) := Id.run do
  if n == ``RulesX.bind then return some (``SCertU.bind,false)
  for (src,dst) in uFamilies do
    if src.isPrefixOf n then
      let name := n.replacePrefix src dst
      if env.contains name then return some (name,src != ``SCertX)
  let some d := env.find? (uRoot n) | return none
  return some (uRoot n, d.type.isForall && d.type.bindingName! == `P &&
    d.type.bindingDomain! == predType)

private def uStep (t : Expr) : Option (Nat × Nat × Bool) :=
  if t.isAppOfArity ``HighCert.ATrackX.issue 16 || t.isAppOfArity ``HighCert.ATrackS.issueX 16 then
    some (11,14,true)
  else if t.isAppOfArity ``HighCert.ATrackC.issue 16 || t.isAppOfArity ``HighCert.ATrackS.issue 16 then
    some (11,14,false)
  else if t.isAppOfArity ``HighCert.ATrackX.memory 19 || t.isAppOfArity ``HighCert.ATrackS.memoryOpX 19 then
    some (13,17,true)
  else if t.isAppOfArity ``HighCert.ATrackC.memory 19 || t.isAppOfArity ``HighCert.ATrackS.memoryOp 19 then
    some (13,17,false)
  else if t.isAppOfArity ``HighCert.ATrackS.memory 20 then some (14,18,false)
  else none

private partial def insertChecks (p : Expr) (e : Expr) : Expr :=
  e.replace fun t => Id.run do
    if t.isAppOfArity ``SCertX.issue 11 then
      let xs := t.getAppArgs.map (insertChecks p)
      if xs[3]!.hasLooseBVars then return some (mkAppN t.getAppFn xs)
      let check := mkAppN (mkConst ``markStack) #[xs[3]!,xs[4]!,xs[9]!,mkConst ``bool_true_rfl]
      return some (mkAppN t.getAppFn (xs.set! 9 check))
    let some (ip,tm,strict) := uStep t | return none
    let xs := t.getAppArgs.map (insertChecks p)
    if xs[8]!.hasLooseBVars then return some (mkAppN t.getAppFn xs)
    let checkedSite := if strict then mkApp2 (mkConst ``TameX) xs[8]! xs[9]!
      else mkApp3 (mkConst ``TameC) xs[8]! xs[9]! xs[6]!
    let check := mkAppN (mkConst ``markTrack)
      #[p,xs[6]!,xs[8]!,checkedSite,xs[ip]!,xs[tm]!,mkConst ``bool_true_rfl]
    return some (mkAppN t.getAppFn (xs.set! tm check))

def replayU (env : Environment) (p : Expr) (e : Expr) : Expr :=
  (insertChecks p e).replace fun t => match t with
    | .const n us => (uTarget env n).map fun (name,extra) =>
      if extra then mkApp (.const name us) p else .const name us
    | _ => none

private def copyTerm (env : Environment) (ty val : Expr) : MetaM (Expr × Expr) :=
  withLocalDecl `P .implicit predType fun p => do
    let ty := replayU env p ty
    let val := replayU env p val
    if ty.hasFVar || val.hasFVar then
      return (← mkForallFVars #[p] ty, ← mkLambdaFVars #[p] val)
    return (ty,val)

private def uScope (n : Name) : Bool :=
  (`Kernel.Proofs.Direct).isPrefixOf n || (`_private.Kernel.Proofs).isPrefixOf n

partial def visitU (n : Name) : StateRefT NameSet MetaM Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let env ← getEnv
  if (uTarget env n).isSome then return
  let some d := env.find? n | return
  let deps := match d with
    | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
    | .thmInfo v => v.type.getUsedConstants
    | _ => #[]
  for c in deps do
    if uScope c then visitU c
  let env ← getEnv
  unless deps.any fun c => (uTarget env c).isSome do return
  let name := uRoot n
  match d with
  | .defnInfo v =>
    let (type,value) ← copyTerm env v.type v.value
    try
      addDecl (.defnDecl { name, levelParams := v.levelParams, type, value,
                           hints := v.hints, safety := v.safety })
    catch ex =>
      throwError "Copy track recheck failed for definition {n}\n{ex.toMessageData}"
  | .thmInfo v =>
    for c in v.value.getUsedConstants do
      if uScope c then visitU c
    let (type,value) ← copyTerm (← getEnv) v.type v.value
    try
      addDecl (.thmDecl { name, levelParams := v.levelParams, type, value })
    catch ex =>
      throwError "Copy track recheck failed for {n}\n{ex.toMessageData}"
  | _ => pure ()

elab "copyu_read " id:ident : command => liftTermElabM do
  let n := `Kernel.Proofs.Direct ++ id.getId
  discard <| (visitU n).run {}
  unless (← getEnv).contains (uRoot n) do
    throwError "No checked copy track produced for {n}"

end Kernel.Proofs.Direct.SlotModel.StackCopy
