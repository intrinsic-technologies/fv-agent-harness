import Kernel.Proofs.UserCopyReplay
import Kernel.Proofs.UserCopyTrackReplay
import Kernel.Proofs.UserCopyCaller

namespace Kernel.Proofs.Direct.CopyGuard.Caller
open Lean Meta Elab Command CopyReplay SlotModel.StackCopy
set_option autoImplicit false

private def slotIndex (type : Expr) : MetaM (Option Nat) :=
  forallTelescope type fun xs _ => do
    let mut first := none
    for k in [0:xs.size] do
      let ty ← inferType xs[k]!
      unless ty.isAppOfArity ``Fin 1 do continue
      if ← isDefEq ty.appArg! (mkNatLit 16) then
        if (← xs[k]!.fvarId!.getUserName) == `i then return some k
        if first.isNone then first := some k
    return first

private def roundIndex (type : Expr) : Option Nat := Id.run do
  unless type.getUsedConstants.contains `Kernel.Proofs.Direct.SlotModel.Schedule.roundSlot do
    return none
  let rec find : Expr → Nat → Option Nat
    | .forallE name _ body _, idx => if name == `n then some idx else find body (idx+1)
    | _, _ => none
  return find type 0

private def atSlot (type value : Expr)
    (tr : Expr → Expr → Expr) : MetaM (Expr × Expr) := do
  let some idx ← slotIndex type | do
    if let some idx := roundIndex type then
      return ← forallBoundedTelescope type (some (idx+1)) fun ys rest => do
        let some slot := rest.find? (fun t =>
          t.isAppOfArity `Kernel.Proofs.Direct.SlotModel.Schedule.roundSlot 2 && !t.hasLooseBVars)
          | throwError "Could not identify the parked slot in {rest}"
        return (← mkForallFVars ys (tr slot rest), ← mkLambdaFVars ys (tr slot (value.beta ys)))
    if type.getUsedConstants.contains `Kernel.Proofs.Direct.SlotModel.SysTransition.PollTickX then
      if let some log := type.find? (fun t =>
          t.isAppOfArity `Kernel.Proofs.Direct.SlotModel.Borrow.Poll.pollJ 1 && !t.appArg!.hasLooseBVars) then
        return (tr log.appArg! type,tr log.appArg! value)
    withLocalDecl `callerSlot .implicit (mkApp (mkConst ``Fin) (mkNatLit 16)) fun i => do
      return (← mkForallFVars #[i] (tr i type), ← mkLambdaFVars #[i] (tr i value))
  forallBoundedTelescope type (some (idx+1)) fun ys rest => do
    let translate := tr ys[idx]!
    return (← mkForallFVars ys (translate rest), ← mkLambdaFVars ys (translate (value.beta ys)))

private def applySlot (s : Substitution) (env : Environment) (i e : Expr) : Expr :=
  e.replace fun t => match t with
    | .const n us => do
      let dst ← s.lookup env n
      let d ← env.find? dst
      let fn := mkConst dst us
      if d.type.isForall && d.type.bindingName! == `callerSlot then
        return mkApp fn i
      return fn
    | _ => none

private def outMotive (e : Expr) : Expr :=
  e.replace fun t => do
    guard (t.isAppOfArity ``Direct.UserCopy.Bulk.Buffers 3)
    let args := t.getAppArgs
    guard (args[0]!.isConstOf ``SlotModel.HighCert.Writable && args[1]!.isBVar &&
      args[2]!.isConstOf ``Bool.true)
    let noDma := mkLambda .anonymous .default (mkConst ``Addr) (mkConst ``False)
    return mkApp3 t.getAppFn args[0]! noDma args[2]!

private def inScope (n : Name) : Bool :=
  (`Kernel.Proofs.Direct).isPrefixOf n || (`_private.Kernel.Proofs).isPrefixOf n

partial def visit (s : Substitution) (n : Name) : StateRefT NameSet MetaM Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let env ← getEnv
  if (s.lookup env n).isSome || (uTarget env n).isSome then return
  let some d := env.find? n | return
  let deps := match d with
    | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
    | .thmInfo v => v.type.getUsedConstants
    | _ => #[]
  for c in deps do
    if inScope c then visit s c
  let env ← getEnv
  unless deps.any fun c => (s.lookup env c).isSome || (uTarget env c).isSome do return
  let mut allDeps := deps
  if let .thmInfo v := d then
    let cs := v.value.getUsedConstants
    for c in cs do
      if inScope c then visit s c
    allDeps := deps ++ cs
  let env ← getEnv
  unless allDeps.any fun c => (s.lookup env c).isSome do
    modify (·.erase n)
    visitU n
    return
  let tr := fun i e => replayU env (mkApp (mkConst ``Entry) i) (applySlot s env i e)
  let name := s.dest ++ n
  try
    match d with
    | .defnInfo v =>
      let (type,value) ← atSlot v.type v.value tr
      addDecl (.defnDecl { name, levelParams := v.levelParams, type, value,
                           hints := v.hints, safety := v.safety })
    | .thmInfo v =>
      let out := `Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyOutEntry
      let value := if v.value.getUsedConstants.contains out then outMotive v.value else v.value
      let (type,value) ← atSlot v.type value tr
      addDecl (.thmDecl { name, levelParams := v.levelParams, type, value })
    | _ => pure ()
  catch ex =>
    throwError "Slot copy recheck failed for {n}\n{ex.toMessageData}"

elab "caller_track " "[" rules:copyReplayRule,* "] " "in " roots:ident+ : command => do
  let mut table : NameMap Name := {}
  for r in rules.getElems do
    let src := r.raw[0].getId
    let dst := r.raw[2].getId
    unless (← getEnv).contains src do throwError "Unknown copy source {src}"
    unless (← getEnv).contains dst do throwError "Unknown copy replacement {dst}"
    table := table.insert src dst
  let s : Substitution := ⟨`Kernel.Proofs.CopyTrack,table⟩
  liftTermElabM do
    discard <| (roots.forM fun r => visit s r.getId).run {}
    for r in roots do
      unless (s.lookup (← getEnv) r.getId).isSome do
        throwError "No slot copy track produced for {r.getId}"
end Kernel.Proofs.Direct.CopyGuard.Caller
