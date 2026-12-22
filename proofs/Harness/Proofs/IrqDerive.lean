import Lean

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768

namespace JobChannel.HTTPS.Agent.Low.Irq.Derive
open Lean Meta Elab Command

private def source := `JobChannel.HTTPS.Agent
private def output := `JobChannel.HTTPS.Agent.Low.Irq
private def runner := `Harness.Spec.Runtime.Run

private def selected (n : Name) : Bool :=
  let k := privateToUserName n
  (source.isPrefixOf k && !output.isPrefixOf k) || runner.isPrefixOf k

private def target (n : Name) : Name :=
  if runner.isPrefixOf n then n.replacePrefix runner (output ++ `Run)
  else if source.isPrefixOf n then n.replacePrefix source output
  else output ++ `Aux ++ n

private structure State where
  names : NameMap Name := {}
  seen : NameSet := {}
  blocked : NameSet := {}
  errors : Array MessageData := #[]
  count : Nat := 0

private abbrev Build := StateT State MetaM

private def bindName (n dst : Name) : Build Unit :=
  modify fun s => {s with names := s.names.insert n dst}

private def reject (n : Name) : Build Unit :=
  modify fun s => {s with blocked := s.blocked.insert n}

private def blocked (e : Expr) : Build Bool := do
  let bad := (← get).blocked
  return !bad.isEmpty && e.getUsedConstants.any bad.contains

private def sampleRetirement (x : Expr) : Option Expr := do
  if x.isAppOfArity `JobChannel.HTTPS.Agent.Low.Trap.TrapKept.withExternal 4 then
    let #[s,t,h,e] := x.getAppArgs | none
    guard (e.isAppOf `X86.State.external && e.appArg!.isAppOf `JobChannel.HTTPS.Agent.Low.Irq.Low.stage)
    return mkApp4 (mkConst `JobChannel.HTTPS.Agent.Low.Irq.trapKeptSample) s t h e.appArg!
  let .app (.app (.app (.app _ external) oracle) diagnostics) trace := x | none
  guard (external.isAppOf `X86.State.external && oracle.isAppOf `X86.State.oracle &&
    trace.isAppOf `X86.State.traceEventsRev && x.isAppOf `X86.State.mk)
  let cpu := external.appArg!
  guard (cpu.isAppOf `JobChannel.HTTPS.Agent.Low.Irq.Low.stage)
  guard (cpu.appArg!.isAppOf `HAdd.hAdd && diagnostics.isAppOf `X86.State.diagnostics &&
    diagnostics.appArg! == oracle.appArg! && trace.appArg! == oracle.appArg!)
  let replacements := x.getAppArgs.map fun a =>
    if a.isAppOf `X86.State.oracle || a.isAppOf `X86.State.traceEventsRev ||
        a.isAppOf `X86.State.Next_IP then
      mkApp a.appFn! cpu
    else a
  return mkAppN x.getAppFn replacements

private def rewriteNames (e : Expr) : Build Expr := do
  let names := (← get).names
  let e := e.replace fun x => do
    let .const n ls := x | none
    return .const (← names.find? n) ls
  let e := e.replace fun x => do
    let .proj n i y := x | none
    return .proj (← names.find? n) i y
  return e.replace sampleRetirement

private def inductiveType (visit : Name → Build Unit) (info : InductiveVal) : Build Unit := do
  let n := info.name
  info.type.getUsedConstants.forM visit
  let ctors ← info.ctors.mapM getConstInfo
  for c in ctors do c.type.getUsedConstants.forM visit
  if (← blocked info.type) || (← ctors.anyM fun c => blocked c.type) then
    reject n
    for k in info.ctors do reject k
    reject (n ++ `rec)
    return
  let type ← rewriteNames info.type
  if type == info.type && (← ctors.allM fun c => do return (← rewriteNames c.type) == c.type) then
    return
  unless info.all == [n] && info.numNested == 0 do
    throwError "provide an explicit adapter for the nested or mutual family {n}"
  bindName n (target n)
  for k in info.ctors do bindName k (target k)
  bindName (n ++ `rec) (target n ++ `rec)
  let rebuilt ← ctors.mapM fun c => do
    return {name := target c.name, type := ← rewriteNames c.type : Constructor}
  addDecl (.inductDecl info.levelParams info.numParams [{name := target n, type, ctors := rebuilt}] false)
  modify fun s => {s with count := s.count + 1}

private partial def visit (n : Name) : Build Unit := do
  if !selected n || (← get).names.contains n || (← get).seen.contains n then return
  modify fun s => {s with seen := s.seen.insert n}
  let name := target n
  let env ← getEnv
  if env.contains name then
    bindName n name
    return
  let publicName := target (privateToUserName n)
  if isPrivateName n && env.contains publicName then
    bindName n publicName
    return
  let ci ← getConstInfo n
  try
    if runner.isPrefixOf n then throwError "missing runner adapter {name}"
    match ci with
    | .ctorInfo c => visit c.induct
    | .recInfo r => r.all.forM visit
    | .inductInfo i => inductiveType visit i
    | .defnInfo _ | .thmInfo _ =>
      ci.type.getUsedConstants.forM visit
      let type ← rewriteNames ci.type
      let missing ← blocked ci.type
      if type == ci.type && ci.isTheorem && !missing then return
      let some body := ci.value? true | throwError "missing body of {n}"
      body.getUsedConstants.forM visit
      if missing || (← blocked body) then
        reject n
        return
      let value ← rewriteNames body
      if type == ci.type && value == body then return
      let levelParams := ci.levelParams
      match ci with
      | .thmInfo _ => addDecl (.thmDecl {name, levelParams, type, value})
      | .defnInfo d =>
        addDecl (.defnDecl {name, levelParams, type, value, hints := d.hints, safety := .safe})
      | _ => throwError "unexpected declaration {n}"
      bindName n name
      modify fun s => {s with count := s.count + 1}
    | _ => return
  catch ex =>
    reject n
    modify fun s => {s with errors := s.errors.push m!"Interrupt adapter needed for {n}\n{ex.toMessageData}"}

elab "derive_irq " decls:ident,+ : command => do
  let requested ← decls.getElems.mapM resolveGlobalConstNoOverload
  let result ← liftTermElabM do
    let mut state : State := {}
    for n in requested do
      let (_,s) ← withCurrHeartbeats <| (visit n).run state
      unless s.names.contains n || s.blocked.contains n do throwError "unchanged interrupt root {n}"
      state := s
    return state
  unless result.errors.isEmpty do
    for err in result.errors do logError err
    throwError "{result.errors.size} interrupt adapters required"
  for n in requested do
    unless (← getEnv).contains (target n) do throwError "missing interrupt proof {target n}"
  logInfo m!"Checked {result.count} declarations on the interrupt clock"

end JobChannel.HTTPS.Agent.Low.Irq.Derive
