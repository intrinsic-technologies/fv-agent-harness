import Lean
import Harness.Proofs.IrqCsQuiet
import Harness.Proofs.IrqCsOperands

set_option autoImplicit false
set_option Elab.async false

namespace JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
open X86 X86.Machine X86.Helpers X86.Runtime Kernel.Spec.Platform Kernel.Spec.Layout

theorem PartialStable.opcode {ι ε α : Type} {x y : ι}
    (a : PartialSpecM ε ICpu α) (h : y = x) (ha : PartialStable a) :
    PartialStable
      (Eq.ndrec_symm (motive := fun _ : ι => PartialSpecM ε ICpu α) a h) := by
  cases h
  exact ha

namespace Derive
open Lean Meta Elab Command

private def checked (n : Name) := `JobChannel.HTTPS.Agent.Low.Irq.CsRefresh.Checked ++ n

private def predicate (ty : Expr) : Option Name :=
  if ty.getForallBody.isAppOf ``PartialSpecM then some ``PartialStable
  else if ty.getForallBody.isAppOf ``SpecM then some ``Stable
  else none

private def terminal (env : Environment) (n : Name) : Bool :=
  if n == ``X86.Instructions.Operations.LMSW || n == ``X86.Instructions.Operations.CLTS then true
  else if let some ci := env.find? (checked n) then
    ci.type.getUsedConstants.any fun c => c == ``Terminal || c == ``PartialTerminal
  else false

private def exitPred (p : Name) : Name :=
  if p == ``Stable then ``Terminal else ``PartialTerminal

private def control (p n : Name) : List Name :=
  match n with
  | ``Bind.bind => if p == ``Stable then [``Stable.modeBind, ``Stable.longBind, ``Stable.inspect, ``Stable.bind] else [p ++ `inspect, p ++ `bind]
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
  | ``Runtime.liftTotal => [p ++ `lift]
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
  | ``Bindings.PhysicalAccess.readPhysicalByte => some ``readStable
  | ``Bindings.PhysicalAccess.writePhysicalByte => some ``writeStable
  | ``Physical_Mem_Write_PTW.Binding.call => some ``pageStable
  | ``Runtime.traceEvent => some ``Stable.trace
  | ``Runtime.print => some ``Stable.diagnostics
  | _ => none

private def rule? (env : Environment) (ps : Array Expr) (n : Name) : Option Expr := do
  if env.contains (checked n) then return mkAppN (mkConst (checked n)) ps
  if n == ``Handle_Exception then return mkAppN (mkConst `JobChannel.HTTPS.Agent.Low.Irq.CsRefresh.exceptionStable) ps
  if n == ``Read_MXCSR_DAZ16.Binding.call then return mkAppN (mkConst ``dazStable) ps
  if n == ``Read_MXCSR_FTZ16.Binding.call then return mkAppN (mkConst ``ftzStable) ps
  if n == ``Other_MSR_Commit.Binding.call then return mkConst ``msrStable
  return mkConst (← primitive n)

private def sameObservation (g : MVarId) : MetaM Unit := do
  let mut lemmas : SimpTheorems := {}
  for n in #[``modeRead, ``DRead, ``LRead, ``SRead, ``PRead, ``ARead, ``GRead, ``ConformingRead, ``CodeRead, ``DPLRead, ``typeRead, ``baseRead, ``limitRead, ``systemRead, ``linearSelfRead, ``linearCodeRead, ``translateRead,
      ``linearSegmentRead, ``dataRead, ``segmentTypeRead, ``violationRead, ``checkLimitRead, ``checkTargetRead, ``pushRead, ``tokenRead, ``shadowRead, ``shadowSwitchRead, ``expectedRead] do
    lemmas ← lemmas.addConst n
  let ctx ← Simp.mkContext { zeta := false, iota := false, proj := false, failIfUnchanged := false }
    #[lemmas] (← getSimpCongrTheorems)
  let (r, _) ← simpGoal g ctx
  match r with
  | none => return
  | some (_, g') => g'.refl

private def applyFirst (g : MVarId) (names : List Name) : MetaM (List MVarId) := do
  for r in names do
    let st ← saveState
    try return ← withReducibleAndInstances (g.applyConst r)
    catch _ => st.restore
  throwError "none of {names} applies to {← g.getType}"

private partial def derive (ps : Array Expr) (g : MVarId) : MetaM Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if t.isForall || t.isLet then return ← derive ps (← g.intros).2
  if t.isAppOf ``Eq then return ← g.refl
  if t.isAppOf ``SameRead then
    if !(t.appArg!.getUsedConstants.contains ``X86.State.CS) then
      let (_, sg) ← (← unfoldTarget g ``SameRead).intros
      return ← sg.refl
    for sg in ← g.applyConst ``SameRead.masks do
      let (_, eq) ← sg.intros
      eq.withContext do sameObservation eq
    return
  let p := t.getAppFn.constName?.getD .anonymous
  let exit := p == ``Terminal || p == ``PartialTerminal
  let quiet := p == ``PartialQuiet
  unless p == ``Stable || p == ``PartialStable || exit || quiet do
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

      if p == ``PartialTerminal && !value.getUsedConstants.any (terminal (← getEnv)) then
        return ← again (body.instantiate1 value)
      let pred := if exit then exitPred pred else if quiet then p else pred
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
  let env ← getEnv
  if quiet then
    if n == ``Runtime.liftTotal then
      let rules := [``PartialQuiet.movss, ``PartialQuiet.rip, ``PartialQuiet.cycle, ``PartialQuiet.mode]
      return ← (← applyFirst g rules).forM (derive ps)
    if n == ``Std.Bits.Zero then return ← applyRule (mkConst ``PartialQuiet.zero)
  if exit then
    if p == ``PartialTerminal && n == ``Bind.bind && a.appFn!.appArg!.getUsedConstants.any (terminal env) then
      return ← applyRule (mkConst ``PartialTerminal.tail)
    if p == ``Terminal && n == ``Bind.bind && a.appFn!.appArg!.getUsedConstants.any (terminal env) then
      return ← applyRule (mkConst ``Terminal.finish)
    let embed := if p == ``Terminal then ``Stable.terminal else ``PartialStable.terminal
    if let some r := rule? env ps n then
      if terminal env n then return ← applyRule r
      return ← applyRule (mkConst embed)
    if n == ``liftM || n == ``MonadLiftT.monadLift then
      if p == ``PartialTerminal && a.appArg!.getUsedConstants.any (terminal env) then
        return ← applyRule (mkConst ``PartialTerminal.fromTotal)
      return ← applyRule (mkConst embed)
    if [``Pure.pure, ``Functor.map, ``Seq.seq, ``Runtime.assert,
        ``MonadExceptOf.throw, ``throw, ``Runtime.liftNoSourceException,
        ``Runtime.liftPartialNoSourceException].contains n then
      return ← applyRule (mkConst embed)
  unless quiet do
    if let some r := rule? env ps n then return ← applyRule r
  if n == ``Bind.bind && p == ``Stable then
    let head := a.appFn!.appArg!.consumeMData.getAppFn.constName?.getD .anonymous
    if head == ``Current_Mode then return ← applyRule (mkConst ``Stable.modeBind)
    if head == ``In_64Bit_Mode then return ← applyRule (mkConst ``Stable.longBind)
  if n == ``ite then
    let xs := a.getAppArgs
    if !xs[1]!.hasFVar || xs[1]!.getUsedConstants.contains ``Execution_Mode.IA32e_Mode then
      let decision ← whnf (mkApp2 (mkConst ``Decidable.decide) xs[1]! xs[2]!)
      if decision.isConstOf ``Bool.true then return ← again xs[3]!
      if decision.isConstOf ``Bool.false then return ← again xs[4]!
  if n == ``modify && p == ``Stable then
    let st ← saveState
    try return ← applyRule (mkConst ``Stable.update)
    catch _ => st.restore
    return ← applyRule (mkConst ``Stable.overwrite)
  if n == ``Pure.pure && a.getAppNumArgs > 4 && p == ``Stable then
    return ← g.withContext do
      return ← applyRule (mkConst ``Stable.frame)
  if n == ``Eq.ndrec_symm && (p == ``PartialStable || p == ``PartialTerminal) then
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
      if info.numAlts < 10 then
        if let .reduced r ← withReducibleAndInstances (reduceMatcher? a) then return ← again r
      if info.numAlts == 1 then
        if let some b ← delta? a then
          let h := b.consumeMData.headBeta.getAppFn.constName?
          if h == some ``Subtype.casesOn || h == some ``Prod.casesOn then return ← again b
    let sub ← g.change (mkApp t.appFn! a) (checkDefEq := false)
    let some gs ← splitTarget? sub | throwError "cannot split {n} in {t}"
    return ← gs.forM (derive ps)
  if let some r ← reduceProj? f then return ← again (mkAppN r a.getAppArgs)
  if (`X86).isPrefixOf n || n.toString.startsWith "_private.X86." ||
      (`JobChannel.HTTPS.Agent.Low.Irq.CsRefresh).isPrefixOf n ||
      (`JobChannel.HTTPS.Agent.Low.IrqTransport).isPrefixOf n then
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
      let env ← getEnv
      let pred := if terminal env ci.name || ci.value!.getUsedConstants.any (terminal env)
        then exitPred pred else pred
      let goal ← mkFreshExprMVar (← mkAppM pred #[a])
      derive ps goal.mvarId!
      let value ← mkLambdaFVars xs (← instantiateMVars goal)
      let type ← mkForallFVars xs (← instantiateMVars (← goal.mvarId!.getType))
      if type.hasMVar || value.hasMVar then throwError "incomplete proof for {ci.name}"
      addDecl <| .thmDecl {name := checked ci.name, levelParams := [], type, value}

private partial def visit (env : Environment) (n : Name)
    (seen : NameSet) (out : Array Name) : NameSet × Array Name := Id.run do
  if seen.contains n || env.contains (checked n) then return (seen,out)

  if n == ``Handle_Exception || n == ``Iret_To_Virtual_8086_Mode then return (seen.insert n,out)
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

  if [``X86.Instructions.Operations.LOAD_FARPTR, ``Segment_Register,
      ``Segment_Register_write, ``X86.CS.setis_code].contains n then return (seen,out)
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
      logError m!"failed {n} — {(← e.toMessageData.toString).take 280}"
  logInfo m!"CS-REFRESH {order.size} actions, {failed.toList.length} failed or skipped"
  for n in roots do
    unless (← getEnv).contains (checked n) do
      throwError "missing proof for {n}"

elab "irq_cs_refresh_actions " roots:ident,+ : command => do
  generate (← roots.getElems.mapM fun r => resolveGlobalConstNoOverload r)

elab "irq_cs_refresh_callees " root:ident : command => do
  let env ← getEnv
  let ci ← getConstInfo (← resolveGlobalConstNoOverload root)
  let children := ci.value!.getUsedConstants.filter fun n =>
    match env.find? n with
    | some info => info.isDefinition && (predicate info.type).isSome &&
        (`X86).isPrefixOf n && !(`X86.Runtime).isPrefixOf n
    | none => false
  if children.isEmpty then throwErrorAt root "no CPU callees in {ci.name}"
  generate (children.qsort Name.lt)

elab "irq_cs_refresh_rejections" : command => do
  let mods := #[`X86.Machine.Bindings.Event, `X86.Machine.Bindings.ShadowStack,
    `X86.Machine.Bindings.Instrumentation]
  generate (mods.map fun m => mkPrivateNameCore m (m ++ `unsupported))

end Derive
end JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
