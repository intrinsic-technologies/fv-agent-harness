import Lean
import Harness.Proofs.IrqNextIPRules

set_option autoImplicit false
set_option Elab.async false

namespace JobChannel.HTTPS.Agent.Low.NextIP
open X86 X86.Machine X86.Helpers X86.Runtime Kernel.Spec.Platform Kernel.Spec.Layout

theorem PartialStable.opcode {ι ε α : Type} {x y : ι}
    (a : PartialSpecM ε ICpu α) (h : y = x) (ha : PartialStable a) :
    PartialStable
      (Eq.ndrec_symm (motive := fun _ : ι => PartialSpecM ε ICpu α) a h) := by
  cases h
  exact ha

namespace Derive
open Lean Meta Elab Command

private def checked (n : Name) := `JobChannel.HTTPS.Agent.Low.NextIP.Checked ++ n

private def predicate (ty : Expr) : Option Name :=
  if ty.getForallBody.isAppOf ``PartialSpecM then some ``PartialStable
  else if ty.getForallBody.isAppOf ``SpecM then some ``Stable
  else none

private def commits (n : Name) : Bool :=
  let s := n.toString
  n == ``Fetch_And_Execute || n == ``Fetch_And_Execute.source || n == ``Next_IP.assign ||
    ((`X86.Instructions).isPrefixOf n && !(`X86.Instructions.Operations).isPrefixOf n &&
      n != ``X86.Instructions.NOP_Address_End) ||
    ["X86.Helpers.Decode_Legacy_", "X86.Helpers.Decode_EVEX_", "X86.Helpers.Decode_VEX_"].any
      fun stem => s.startsWith stem && (s.drop stem.length).toString.toList.head?.any Char.isDigit

private def donePred (p : Name) := if p == ``PartialStable then ``PartialDone else ``Done

private def commitsExpr (a : Expr) : Bool :=
  a.getUsedConstants.any commits ||
    (a.find? fun e => e.isAppOfArity ``modify 4 &&
      !(e.getUsedConstants.contains ``X86.State.Next_IP)).isSome

private def control (p n : Name) : List Name :=
  match n with
  | ``Bind.bind => [p ++ `inspect, p ++ `bind]
  | ``Pure.pure => [p ++ `ret]
  | ``Functor.map => [p ++ `project, p ++ `map]
  | ``Seq.seq => [p ++ `seq]
  | ``ite => [p ++ `branch]
  | ``dite => [p ++ `dependentIf]
  | ``modify => [p ++ `update]
  | ``Runtime.assert => [p ++ `check]
  | ``MonadExcept.tryCatch | ``MonadExceptOf.tryCatch => [p ++ `handle]
  | ``MonadExceptOf.throw | ``throw => [p ++ `fail]
  | ``Runtime.liftNoSourceException | ``Runtime.liftPartialNoSourceException => [p ++ `widen]
  | ``Runtime.liftTotal => [``PartialStable.lift]
  | ``ForIn.forIn =>
    if p == ``Stable then [p ++ `list, p ++ `range]
    else [p ++ `loop, p ++ `list, p ++ `range]
  | ``MonadLiftT.monadLift | ``liftM =>
    if p == ``Stable then [p ++ `result, p ++ `resultEmpty, p ++ `resultSameEmpty]
    else [p ++ `result, p ++ `fromExcept, p ++ `fromEmpty, p ++ `fromTotal]
  | ``WellFounded.Nat.fix => [``Stable.wf]
  | _ => []

private def primitive (n : Name) : Option Name :=
  match n with
  | ``UNSPECIFIED => some ``Stable.unspecified
  | ``Bindings.PhysicalAccess.writePhysicalByte => some ``writeStable
  | ``Physical_Mem_Write_PTW.Binding.call => some ``pageStable
  | ``Runtime.traceEvent => some ``Stable.trace
  | ``Runtime.print => some ``Stable.diagnostics
  | _ => none

private def rule? (env : Environment) (ps : Array Expr) (n : Name) : Option Expr := do
  if env.contains (checked n) then return mkAppN (mkConst (checked n)) ps
  if n == ``Handle_Exception then return mkAppN (mkConst `JobChannel.HTTPS.Agent.Low.NextIP.exceptionStable) ps
  return mkConst (← primitive n)

private def applyFirst (g : MVarId) (names : List Name) : MetaM (List MVarId) := do
  for r in names do
    let st ← saveState
    try return ← withReducibleAndInstances (g.applyConst r)
    catch _ => st.restore
  throwError "none of {names} applies to {← g.getType}"

partial def derive (ps : Array Expr) (g : MVarId) : MetaM Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if t.isForall || t.isLet then return ← derive ps (← g.intros).2
  if t.isAppOf ``Eq then return ← g.refl
  let p := t.getAppFn.constName?.getD .anonymous
  let done := p == ``Done || p == ``PartialDone
  unless p == ``Stable || p == ``PartialStable || done do
    throwError "unexpected preservation obligation {t}"
  let a := t.appArg!.consumeMData.headBeta.consumeMData
  let f := a.getAppFn
  let n := f.constName?.getD .anonymous
  let again := fun x => do
    derive ps (← g.change (mkApp t.appFn! x) (checkDefEq := false))
  let applyRule := fun r => do
    let goals ← withReducibleAndInstances <| g.apply r
    goals.forM (derive ps)
  if let .letE name ty value body _ := a then
    if let some pred := predicate ty then
      let exits := value.getUsedConstants.any fun n =>
        n == ``Unimplemented_Feature || n == ``throw || n == ``MonadExceptOf.throw ||
          n == ``Report_Invalid_Opcode
      let pred := if done && (commitsExpr value || exits) then donePred pred else pred
      let contract : Expr → MetaM Expr := fun j => forallTelescope ty fun xs _ => do
        mkForallFVars xs (← mkAppM pred #[mkAppN j xs])
      let hv ← mkFreshExprMVar (← contract value)
      derive ps hv.mvarId!
      return ← withLocalDeclD name ty fun j => do
        withLocalDeclD `preserves (← contract j) fun hj => do
          let hf ← mkFreshExprMVar (mkApp t.appFn! (body.instantiate1 j))
          derive ps hf.mvarId!
          g.assign (mkApp2 (← mkLambdaFVars #[j,hj] (← instantiateMVars hf)) value hv)
    return ← again (body.instantiate1 value)
  if f.isFVar then
    for ld in ← getLCtx do
      let c := ld.type.getForallBody
      if c.isAppOf p && c.appArg!.getAppFn == f then return ← applyRule ld.toExpr
    throwError "unresolved action callback {a}"
  if done && n == ``Unimplemented_Feature then return ← applyRule (mkConst ``Done.unimplemented)
  if done && n == ``Next_IP.assign then return ← applyRule (mkConst ``Done.assignment)
  if done && n == ``Bind.bind then
    let first := a.getAppArgs[a.getAppNumArgs-2]!.consumeMData.headBeta.consumeMData
    if commitsExpr first || first.isAppOf ``Unimplemented_Feature ||
        ((first.isAppOf ``liftTotal || first.isAppOf ``liftM || first.isAppOf ``MonadLiftT.monadLift) &&
          (first.appArg!.isAppOf ``Unimplemented_Feature || first.appArg!.isAppOf ``Report_Invalid_Opcode)) then
      return ← applyRule (mkConst (p ++ `post))
    if first.getAppFn.isFVar then
      for ld in ← getLCtx do
        let c := ld.type.getForallBody
        if c.isAppOf p && c.appArg!.getAppFn == first.getAppFn then
          return ← applyRule (mkConst (p ++ `post))
  if done && n == ``liftTotal then return ← applyRule (mkConst ``PartialDone.lift)
  if done && (n == ``liftM || n == ``MonadLiftT.monadLift) then
    return ← (← applyFirst g [p ++ `invalid, p ++ `fromTotal]).forM (derive ps)
  if let some r := rule? (← getEnv) ps n then return ← applyRule r
  if n == ``X86.accelerated then
    let xs := a.getAppArgs
    if xs.size ≥ 3 then
      let eq0 := mkApp3 (mkConst ``X86.Accelerate.fast_eq) xs[0]! xs[1]! xs[2]!
      let rest := xs[3:].toArray
      let eq ← rest.foldlM (fun h arg => mkCongrFun h arg) eq0
      let target' := mkApp t.appFn! (mkAppN xs[1]! rest)
      let targetEq ← mkCongrArg t.appFn! eq
      return ← derive ps (← g.replaceTargetEq target' targetEq)
  if n == ``Pure.pure && a.getAppNumArgs > 4 && p == ``Stable then
    return ← g.withContext do
      let (_, sub) ← (← unfoldTarget g ``Stable).intros
      sub.refl
  if n == ``Eq.ndrec_symm && (p == ``PartialStable || p == ``PartialDone) then
    let xs := a.getAppArgs
    let inner ← mkFreshExprMVar (mkApp t.appFn! xs[3]!)
    derive ps inner.mvarId!
    let transport := mkAppN (mkConst (p ++ `opcode))
      #[xs[0]!, t.getAppArgs[0]!, t.getAppArgs[1]!, xs[1]!, xs[4]!, xs[3]!, xs[5]!, inner]
    g.assign transport
    return
  let rules := control p n
  unless rules.isEmpty do return ← (← applyFirst g rules).forM (derive ps)
  if n == ``Subtype.casesOn || n == ``Prod.casesOn then
    let xs := a.getAppArgs
    let rule := p ++ (if n == ``Subtype.casesOn then `subtype else `pair)
    let (b,c) := if n == ``Subtype.casesOn then (t.getAppArgs[1]!,xs[1]!)
                 else (xs[1]!,t.getAppArgs[1]!)
    return ← applyRule (mkApp6 (mkConst rule) t.getAppArgs[0]! xs[0]! b c xs[3]! xs[4]!)
  if (← isMatcher n) || n.toString.endsWith ".casesOn" then

    if let some info ← getMatcherInfo? n then

      if info.numAlts > 100 then
        if let some b ← delta? a then return ← again b
      if info.numAlts == 1 then
        if let some b ← delta? a then
          let h := b.consumeMData.headBeta.getAppFn.constName?
          if h == some ``Subtype.casesOn || h == some ``Prod.casesOn then return ← again b
    let sub ← g.change (mkApp t.appFn! a) (checkDefEq := false)
    let some gs ← splitTarget? sub | throwError "cannot split {n} in {t}"
    return ← gs.forM (derive ps)
  if let some r ← reduceProj? f then return ← again (mkAppN r a.getAppArgs)
  if (`X86).isPrefixOf n || n.toString.startsWith "_private.X86." ||
      (`JobChannel.HTTPS.Agent.Low.NextIP).isPrefixOf n then
    if let some b ← delta? a then return ← again b
  throwError "unresolved action {n} in {t}"

private partial def operands (f ty : Expr) (xs : Array Expr)
    (k : Expr → Array Expr → MetaM Unit) : MetaM Unit := do
  match ty with
  | .forallE n dom body bi =>
    let next := fun x ys => operands (mkApp f x) (body.instantiate1 x) ys k
    if bi.isInstImplicit then next (← synthInstance dom) xs
    else if n == `σ && bi.isImplicit && dom.isSort then next (mkConst ``Kernel.Spec.Uart.Bus) xs
    else withLocalDecl n bi dom fun x => next x (xs.push x)
  | _ => k f xs

private def prove (ci : ConstantInfo) : MetaM Unit :=
  withLocalDeclD `L (mkConst ``LayoutConfig) fun layout =>
  withLocalDeclD `sb (mkConst ``StaticPlatformBindings) fun sb =>
  withLocalDeclD `tsc (mkApp (mkConst ``BitVec) (mkNatLit 64)) fun tsc =>
  withLocalDeclD `hv (mkApp2 (mkConst ``IrqBindings) layout sb) fun hv => do
  let ps := #[layout,sb,tsc,hv]
  withLetDecl `bindings (mkConst ``Bindings) (mkApp2 (mkConst ``mkStepBindings) sb tsc) fun b =>
    operands (mkConst ci.name) ci.type (ps.push b) fun a xs => do
      let some pred := predicate ci.type | throwError "unexpected action type {ci.type}"
      let pred := if commits ci.name then donePred pred else pred
      let goal ← mkFreshExprMVar (← mkAppM pred #[a])
      derive ps goal.mvarId!
      let value ← mkLambdaFVars xs (← instantiateMVars goal)
      let type ← mkForallFVars xs (← instantiateMVars (← goal.mvarId!.getType))
      if type.hasMVar || value.hasMVar then throwError "incomplete proof for {ci.name}"
      addDecl <| .thmDecl {name := checked ci.name, levelParams := [], type, value}

private partial def visit (env : Environment) (n : Name)
    (seen : NameSet) (out : Array Name) : NameSet × Array Name := Id.run do
  if seen.contains n || env.contains (checked n) then return (seen,out)
  if n == ``Handle_Exception || n == ``Next_IP.assign then return (seen.insert n,out)
  if (`X86.Instructions.Operations).isPrefixOf n then return (seen.insert n,out)
  let mut seen := seen.insert n
  let mut out := out
  let some (.defnInfo ci) := env.find? n | return (seen,out)
  unless (predicate ci.type).isSome do return (seen,out)
  if (`X86.Runtime).isPrefixOf n then return (seen,out)
  let code := if (`X86.Instructions).isPrefixOf n then ci.value.replace (fun a =>
    if a.isAppOf ``Bind.bind && a.getAppNumArgs ≥ 6 then
      let b := a.getAppArgs[a.getAppNumArgs-2]!.consumeMData
      if commitsExpr b || (b.isAppOf ``liftTotal && commitsExpr b.appArg!) then some b else none
    else none) else ci.value
  for child in code.getUsedConstants.qsort Name.lt do
    if (`X86).isPrefixOf child || child.toString.startsWith "_private.X86." then
      let (s,o) := visit env child seen out
      seen := s
      out := o
  return (seen, out.push n)

private def generate (roots : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut order := #[]
  for n in roots do
    let (s,ns) := visit env n seen order
    seen := s
    order := ns
  let mut failed : NameSet := {}
  for n in order do
    let ci ← getConstInfo n
    if ci.value!.getUsedConstants.any failed.contains then
      failed := failed.insert n
      continue
    try
      liftTermElabM <| withCurrHeartbeats <| prove ci
    catch e =>
      failed := failed.insert n
      logError m!"failed {n} — {e.toMessageData}"
  logInfo m!"NEXT_IP {order.size} actions, {failed.toList.length} failed or skipped"
  for n in roots do
    unless (← getEnv).contains (checked n) do
      throwError "missing proof for {n}"

elab "irq_next_actions " roots:ident,+ : command => do
  generate (← roots.getElems.mapM fun r => resolveGlobalConstNoOverload r)

elab "irq_next_callees " root:ident : command => do
  let env ← getEnv
  let ci ← getConstInfo (← resolveGlobalConstNoOverload root)
  let children := ci.value!.getUsedConstants.filter fun n =>
    match env.find? n with
    | some info => info.isDefinition && (predicate info.type).isSome &&
        (`X86).isPrefixOf n && !(`X86.Runtime).isPrefixOf n
    | none => false
  if children.isEmpty then throwErrorAt root "no CPU callees in {ci.name}"
  generate (children.qsort Name.lt)

elab "irq_next_rejections" : command => do
  let mods := #[`X86.Machine.Bindings.Event, `X86.Machine.Bindings.ShadowStack,
    `X86.Machine.Bindings.Instrumentation]
  generate (mods.map fun m => mkPrivateNameCore m (m ++ `unsupported))

end Derive
end JobChannel.HTTPS.Agent.Low.NextIP
