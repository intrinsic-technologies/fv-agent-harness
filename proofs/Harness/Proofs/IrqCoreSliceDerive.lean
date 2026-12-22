import Lean
import Harness.Proofs.IrqCoreSliceBindings

set_option autoImplicit false
set_option Elab.async false

namespace JobChannel.HTTPS.Agent.Low.IrqSlice
open X86 X86.Machine X86.Helpers X86.Runtime Kernel.Spec.Platform Kernel.Spec.Layout

theorem PartialKeeps.opcode {ι ε α : Type} {x y : ι}
    (a : PartialSpecM ε ICpu α) (h : y = x) (ha : PartialKeeps a) :
    PartialKeeps
      (Eq.ndrec_symm (motive := fun _ : ι => PartialSpecM ε ICpu α) a h) := by
  cases h
  exact ha

namespace Derive
open Lean Meta Elab Command

private def checked (n : Name) := `JobChannel.HTTPS.Agent.Low.IrqSlice.Checked ++ n

private def predicate (ty : Expr) : Option Name :=
  if ty.getForallBody.isAppOf ``PartialSpecM then some ``PartialKeeps
  else if ty.getForallBody.isAppOf ``SpecM then some ``Keeps
  else none

private def control (p n : Name) : List Name :=
  match n with
  | ``Bind.bind => [p ++ `bind]
  | ``Pure.pure => [p ++ `ret]
  | ``Functor.map => [p ++ `map]
  | ``Seq.seq => [p ++ `seq]
  | ``ite => [p ++ `branch]
  | ``dite => [p ++ `dependentIf]
  | ``modify => [p ++ `update]
  | ``MonadState.get | ``MonadStateOf.get => [p ++ `read]
  | ``getThe => [``Keeps.getThe]
  | ``Runtime.assert => [p ++ `check]
  | ``MonadExcept.tryCatch | ``MonadExceptOf.tryCatch => [p ++ `handle]
  | ``MonadExceptOf.throw | ``throw => [p ++ `fail]
  | ``Runtime.liftNoSourceException | ``Runtime.liftPartialNoSourceException => [p ++ `widen]
  | ``Runtime.liftTotal => [``PartialKeeps.lift]
  | ``ForIn.forIn =>
    if p == ``Keeps then [p ++ `list, p ++ `range]
    else [p ++ `loop, p ++ `list, p ++ `range]
  | ``MonadLiftT.monadLift | ``liftM =>
    if p == ``Keeps then [p ++ `result, p ++ `resultEmpty, p ++ `resultSameEmpty]
    else [p ++ `result, p ++ `fromExcept, p ++ `fromEmpty, p ++ `fromTotal]
  | ``WellFounded.Nat.fix => [``Keeps.wf]
  | _ => []

private def primitive (n : Name) : Option Name :=
  match n with
  | ``UNSPECIFIED => some ``Keeps.unspecified
  | ``Bindings.PhysicalAccess.writePhysicalByte => some ``writeKeeps
  | ``Physical_Mem_Write_PTW.Binding.call => some ``pageKeeps
  | ``Runtime.traceEvent => some ``Keeps.trace
  | ``Runtime.print => some ``Keeps.diagnostics
  | _ => none

private def rule? (env : Environment) (ps : Array Expr) (n : Name) : Option Expr := do
  if env.contains (checked n) then return mkAppN (mkConst (checked n)) ps
  if n == ``Handle_Exception then return mkAppN (mkConst `JobChannel.HTTPS.Agent.Low.IrqSlice.exceptionKeeps) ps
  if n == ``Read_MXCSR_DAZ16.Binding.call then return mkAppN (mkConst ``dazKeeps) ps
  if n == ``Read_MXCSR_FTZ16.Binding.call then return mkAppN (mkConst ``ftzKeeps) ps
  if n == ``Other_MSR_Commit.Binding.call then return mkConst ``msrKeeps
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
  if t.isAppOf ``Effect then
    let same := mkApp (mkConst ``Effect.same) t.getAppArgs[0]!
    if ← isDefEq (← inferType same) t then return ← g.assign same
    throwError "unresolved state update {t}"
  let p := t.getAppFn.constName?.getD .anonymous
  unless p == ``Keeps || p == ``PartialKeeps do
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
  if let some r := rule? (← getEnv) ps n then return ← applyRule r
  if n == ``Pure.pure && a.getAppNumArgs > 4 && p == ``Keeps then
    return ← applyRule (mkConst ``Keeps.same)
  if n == ``Eq.ndrec_symm && p == ``PartialKeeps then
    let xs := a.getAppArgs
    let inner ← mkFreshExprMVar (mkApp t.appFn! xs[3]!)
    derive ps inner.mvarId!
    let transport := mkAppN (mkConst ``PartialKeeps.opcode)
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
      (`JobChannel.HTTPS.Agent.Low.IrqTransport).isPrefixOf n ||
      (`JobChannel.HTTPS.Agent.Low.IrqAnchor).isPrefixOf n then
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
      let goal ← mkFreshExprMVar (← mkAppM pred #[a])
      derive ps goal.mvarId!
      let value ← mkLambdaFVars xs (← instantiateMVars goal)
      let type ← mkForallFVars xs (← instantiateMVars (← goal.mvarId!.getType))
      if type.hasMVar || value.hasMVar then throwError "incomplete proof for {ci.name}"
      addDecl <| .thmDecl {name := checked ci.name, levelParams := [], type, value}

private partial def visit (env : Environment) (n : Name)
    (seen : NameSet) (out : Array Name) : NameSet × Array Name := Id.run do
  if seen.contains n || env.contains (checked n) then return (seen,out)
  if n == ``Handle_Exception || n == ``Event_Blocked.setNMI_BLOCKED then
    return (seen.insert n, out)
  let mut seen := seen.insert n
  let mut out := out
  let some (.defnInfo ci) := env.find? n | return (seen,out)
  unless (predicate ci.type).isSome do return (seen,out)
  if (`X86.Runtime).isPrefixOf n then return (seen,out)
  for child in ci.value.getUsedConstants.qsort Name.lt do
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
  logInfo m!"SLICE {order.size} actions, {failed.toList.length} failed or skipped"
  for n in roots do
    unless (← getEnv).contains (checked n) do
      throwError "missing proof for {n}"

elab "irq_slice_actions " roots:ident,+ : command => do
  generate (← roots.getElems.mapM fun r => resolveGlobalConstNoOverload r)

elab "irq_slice_callees " root:ident : command => do
  let env ← getEnv
  let ci ← getConstInfo (← resolveGlobalConstNoOverload root)
  let children := ci.value!.getUsedConstants.filter fun n =>
    match env.find? n with
    | some info => n != ``Decode_Legacy_0_Opcode_CF && info.isDefinition && (predicate info.type).isSome &&
        (`X86).isPrefixOf n && !(`X86.Runtime).isPrefixOf n
    | none => false
  if children.isEmpty then throwErrorAt root "no CPU callees in {ci.name}"
  generate (children.qsort Name.lt)

elab "irq_slice_rejections" : command => do
  let mods := #[`X86.Machine.Bindings.Event, `X86.Machine.Bindings.ShadowStack,
    `X86.Machine.Bindings.Instrumentation]
  generate (mods.map fun m => mkPrivateNameCore m (m ++ `unsupported))

end Derive
end JobChannel.HTTPS.Agent.Low.IrqSlice
