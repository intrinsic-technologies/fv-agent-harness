import Harness.Proofs.IrqCoreParts

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.Low.IrqGuard
open X86 X86.Machine X86.Helpers X86.Runtime Kernel.Spec.Platform Kernel.Spec.Layout
open IrqAnchor (ICpu IrqBindings)
open scoped X86.Machine.Hardware

def Effect (s t : ICpu) : Prop := IrqSlice.Effect s t ∨ IrqAnchor.Effect s t

theorem Effect.event {s t : ICpu} (h : Effect s t) : t.Current_Event = s.Current_Event := by
  rcases h with a|a
  · exact a.2
  · exact congrArg (·.Current_Event) a

variable {ε α β : Type} {s t u : ICpu}

theorem Effect.after (a : Effect s t) (b : IrqSlice.Effect t u) (c : IrqAnchor.Effect t u) :
    Effect s u := a.imp (·.trans b) (·.trans c)

theorem Effect.before (a : Effect t u) (b : IrqSlice.Effect s t) (c : IrqAnchor.Effect s t) :
    Effect s u := a.imp b.trans c.trans

def Tracks (a : PartialSpecM ε ICpu α) : Prop :=
  ∀ s r t, a.run s = some (r, t) → Effect s t

namespace Tracks
variable {a : PartialSpecM ε ICpu α}

theorem anchor (ha : IrqAnchor.PartialKeeps a) : Tracks a :=
  fun _ _ _ h => Or.inr (ha _ _ _ h)

theorem slice (ha : IrqSlice.PartialKeeps a) : Tracks a :=
  fun _ _ _ h => Or.inl (ha _ _ _ h)

theorem left {k : α → PartialSpecM ε ICpu β} (ha : Tracks a)
    (hk : ∀ x, IrqSlice.PartialKeeps (k x)) (hj : ∀ x, IrqAnchor.PartialKeeps (k x)) :
    Tracks (a >>= k) := by
  intro s r t run
  change (a.run s >>= _) = some (r,t) at run
  cases eq : a.run s with
  | none => rw [eq] at run; contradiction
  | some pair =>
    obtain ⟨y,u⟩ := pair
    rw [eq] at run
    have h := ha _ _ _ eq
    cases y with
    | ok x => exact h.after (hk x u _ _ run) (hj x u _ _ run)
    | error e =>
      change some (.error e, u) = some (r,t) at run
      cases run
      exact h

theorem right {k : α → PartialSpecM ε ICpu β}
    (hk : ∀ x, Tracks (k x)) (ha : IrqSlice.PartialKeeps a) (hb : IrqAnchor.PartialKeeps a) :
    Tracks (a >>= k) := by
  intro s r t run
  change (a.run s >>= _) = some (r,t) at run
  cases eq : a.run s with
  | none => rw [eq] at run; contradiction
  | some pair =>
    obtain ⟨y,u⟩ := pair
    rw [eq] at run
    cases y with
    | ok x => exact (hk x u _ _ run).before (ha _ _ _ eq) (hb _ _ _ eq)
    | error e =>
      change some (.error e, u) = some (r,t) at run
      cases run
      exact Or.inl (ha _ _ _ eq)

theorem handle {k : Runtime.Error ε → PartialSpecM ε ICpu α} (ha : Tracks a)
    (hk : ∀ e, IrqSlice.PartialKeeps (k e)) (hj : ∀ e, IrqAnchor.PartialKeeps (k e)) :
    Tracks (tryCatch a k) := by
  intro s r t run
  change (a.run s >>= _) = some (r,t) at run
  cases eq : a.run s with
  | none => rw [eq] at run; contradiction
  | some pair =>
    obtain ⟨y,u⟩ := pair
    rw [eq] at run
    have h := ha _ _ _ eq
    cases y with
    | error e => exact h.after (hk e u _ _ run) (hj e u _ _ run)
    | ok x =>
      change some (.ok x, u) = some (r,t) at run
      cases run
      exact h

theorem branch (c : Prop) [Decidable c] {x y : PartialSpecM ε ICpu α}
    (hx : c → Tracks x) (hy : ¬ c → Tracks y) : Tracks (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem dependentIf (c : Prop) [Decidable c]
    (x : c → PartialSpecM ε ICpu α) (y : ¬ c → PartialSpecM ε ICpu α)
    (hx : ∀ h, Tracks (x h)) (hy : ∀ h, Tracks (y h)) :
    Tracks (dite c x y) := by
  split
  · apply hx
  · apply hy

theorem pair {γ : Type} (x : α × β) (f : α → β → PartialSpecM ε ICpu γ)
    (h : Tracks (f x.1 x.2)) : Tracks (Prod.casesOn x f) := by
  cases x
  exact h

theorem opcode {ι : Type} {x y : ι}
    (a : PartialSpecM ε ICpu α) (h : y = x) (ha : Tracks a) :
    Tracks (Eq.ndrec_symm (motive := fun _ : ι => PartialSpecM ε ICpu α) a h) := by
  cases h
  exact ha

end Tracks

namespace Derive
open Lean Meta Elab Command

private def checked (n : Name) := `JobChannel.HTTPS.Agent.Low.IrqGuard.Checked ++ n

private def dispatch (a : Expr) : Bool :=
  a.getUsedConstants.any fun n =>
    n == ``Decode_Legacy_0 ||
    n == ``Fetch_And_Execute || n == ``Fetch_And_Execute.source ||
    n == ``IrqTransport.ordinaryAction

private partial def derive (ps : Array Expr) (g : MVarId) : MetaM Unit := g.withContext do
  Core.checkMaxHeartbeats "irq_guard"
  let t ← instantiateMVars (← g.getType)
  if t.isForall || t.isLet then return ← derive ps (← g.intros).2
  if t.isAppOf ``IrqAnchor.PartialKeeps then
    try return ← IrqAnchor.Derive.derive ps g
    catch err => throwError "anchor {t.appArg!.getAppFn.constName?} — {err.toMessageData}"
  if t.isAppOf ``IrqSlice.PartialKeeps then
    try return ← IrqSlice.Derive.derive ps g
    catch err => throwError "slice {t.appArg!.getAppFn.constName?} — {err.toMessageData}"
  unless t.isAppOf ``Tracks do throwError "unexpected split target {t}"
  let a := t.appArg!.consumeMData.headBeta.consumeMData
  let n := a.getAppFn.constName?.getD .anonymous
  let again := fun x => do
    derive ps (← g.change (mkApp t.appFn! x) (checkDefEq := false))
  let applyRule := fun r => do
    let goals ← withReducibleAndInstances <| g.apply r
    goals.forM (derive ps)
  if let .letE _ _ value body _ := a then return ← again (body.instantiate1 value)
  if (← getEnv).contains (checked n) then
    return ← applyRule (mkAppN (mkConst (checked n)) ps)
  if n == ``X86.accelerated then
    let xs := a.getAppArgs
    if xs.size ≥ 3 then
      let eq0 := mkApp3 (mkConst ``X86.Accelerate.fast_eq) xs[0]! xs[1]! xs[2]!
      let rest := xs[3:].toArray
      let eq ← rest.foldlM (fun h arg => mkCongrFun h arg) eq0
      let target' := mkApp t.appFn! (mkAppN xs[1]! rest)
      let targetEq ← mkCongrArg t.appFn! eq
      return ← derive ps (← g.replaceTargetEq target' targetEq)
  if !dispatch a then return ← applyRule (mkConst ``Tracks.slice)
  if n == ``Bind.bind then
    let rule := if dispatch a.appFn!.appArg! then ``Tracks.left else ``Tracks.right
    return ← applyRule (mkConst rule)
  if n == ``MonadExcept.tryCatch || n == ``MonadExceptOf.tryCatch then
    return ← applyRule (mkConst ``Tracks.handle)
  if n == ``ite then return ← applyRule (mkConst ``Tracks.branch)
  if n == ``Eq.ndrec_symm then
    let xs := a.getAppArgs
    let inner ← mkFreshExprMVar (mkApp t.appFn! xs[3]!)
    derive ps inner.mvarId!
    let transport := mkAppN (mkConst ``Tracks.opcode)
      #[xs[0]!, t.getAppArgs[0]!, t.getAppArgs[1]!, xs[1]!, xs[4]!, xs[3]!, xs[5]!, inner]
    g.assign transport
    return
  if n == ``dite then return ← applyRule (mkConst ``Tracks.dependentIf)
  if n == ``Runtime.liftTotal then return ← applyRule (mkConst ``Tracks.anchor)
  if n == ``Prod.casesOn then
    let xs := a.getAppArgs
    return ← applyRule (mkApp6 (mkConst ``Tracks.pair) t.getAppArgs[0]! xs[0]! xs[1]!
      t.getAppArgs[1]! xs[3]! xs[4]!)
  if (← isMatcher n) || n.toString.endsWith ".casesOn" then
    if let some info ← getMatcherInfo? n then
      if info.numAlts > 100 || info.numAlts == 1 then
        if let some b ← delta? a then return ← again b
    let sub ← g.change (mkApp t.appFn! a) (checkDefEq := false)
    let some gs ← (try splitTarget? sub catch err => throwError "split {n} — {err.toMessageData}") | throwError "cannot split {n}"
    return ← gs.forM (derive ps)
  if let some b ← delta? a then return ← again b
  throwError "unexpected dispatch {n}"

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
      let goal ← mkFreshExprMVar (← mkAppM ``Tracks #[a])
      derive ps goal.mvarId!
      let value ← mkLambdaFVars xs (← instantiateMVars goal)
      let type ← mkForallFVars xs (← instantiateMVars (← goal.mvarId!.getType))
      if type.hasMVar || value.hasMVar then throwError "incomplete proof for {ci.name}"
      addDecl <| .thmDecl {name := checked ci.name, levelParams := [], type, value}

elab "irq_guard " root:ident : command => do
  let ci ← getConstInfo (← resolveGlobalConstNoOverload root)
  liftTermElabM <| withCurrHeartbeats <| prove ci

end Derive
end JobChannel.HTTPS.Agent.Low.IrqGuard
