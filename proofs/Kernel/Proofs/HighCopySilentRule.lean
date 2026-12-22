import Lean
import Kernel.Proofs.HighCopySilentAdmin
import Kernel.Proofs.RunGuardAdminPath

namespace Kernel.Proofs.Direct.RunIngress.Silent
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

namespace W
section
variable [Kernel.Proofs.NetworkConfig] (w : InitialWorld)

theorem Plan.here {e : PlatformEnv} {sig : SignalSchedule} {P : Check} {i : Nat}
    {b : PlatformState} {R : Resume.Post} (r : R i b) : Silent.Plan w e sig P i b R :=
  Resume.Plan.here r

theorem Plan.bind {e : PlatformEnv} {sig : SignalSchedule} {P : Check} {i : Nat}
    {b : PlatformState} {R S : Resume.Post} (h : Silent.Plan w e sig P i b R)
    (f : ∀ {j : Nat} {c : PlatformState}, R j c → Silent.Plan w e sig P j c S) :
    Silent.Plan w e sig P i b S :=
  Resume.Plan.bind h f

theorem Plan.weaken {e : PlatformEnv} {sig : SignalSchedule} {P : Check} {i : Nat}
    {b : PlatformState} {R S : Resume.Post} (h : Silent.Plan w e sig P i b R)
    (f : ∀ {j : Nat} {c : PlatformState}, R j c → S j c) : Silent.Plan w e sig P i b S :=
  Resume.Plan.weaken h f

theorem Plan.map {e : PlatformEnv} {sig : SignalSchedule} {P Q : Check} {i : Nat}
    {b : PlatformState} {R : Resume.Post} (h : Silent.Plan w e sig P i b R)
    (f : ∀ (k : Nat) (x y : PlatformState) (o : StepObs), Edge e sig k x y o → P k x y o → Q k x y o) :
    Silent.Plan w e sig Q i b R :=
  Silent.project w h f

theorem PlanCost.bind {e : PlatformEnv} {sig : SignalSchedule} {P : Check} {n m i : Nat}
    {b : PlatformState} {R S : Resume.Post} (h : Silent.PlanCost w e sig P n i b R)
    (f : ∀ {j : Nat} {c : PlatformState}, R j c → Silent.PlanCost w e sig P m j c S) :
    Silent.PlanCost w e sig P (n+m) i b S :=
  Resume.PlanCost.bind h f

theorem PlanCost.weaken {e : PlatformEnv} {sig : SignalSchedule} {P : Check} {i n : Nat}
    {b : PlatformState} {R S : Resume.Post} (h : Silent.PlanCost w e sig P n i b R)
    (f : ∀ {j : Nat} {c : PlatformState}, R j c → S j c) : Silent.PlanCost w e sig P n i b S :=
  Resume.PlanCost.weaken h f

theorem PlanCost.map {e : PlatformEnv} {sig : SignalSchedule} {P Q : Check} {i n : Nat}
    {b : PlatformState} {R : Resume.Post} (h : Silent.PlanCost w e sig P n i b R)
    (f : ∀ (k : Nat) (x y : PlatformState) (o : StepObs), Edge e sig k x y o → P k x y o → Q k x y o) :
    Silent.PlanCost w e sig Q n i b R :=
  Silent.projectCost w h f

theorem PlanCost.plan {e : PlatformEnv} {sig : SignalSchedule} {P : Check} {i n : Nat}
    {b : PlatformState} {R : Resume.Post} (h : Silent.PlanCost w e sig P n i b R) :
    Silent.Plan w e sig P i b R :=
  Resume.PlanCost.plan h

theorem PlanCost.history {e : PlatformEnv} {sig : SignalSchedule} {P : Check} {i n : Nat}
    {b : PlatformState} {R : Resume.Post} (h : Silent.PlanCost w e sig P n i b R) :
    Silent.PlanCost w e sig P n i b (fun j c => Span e sig P i b j c ∧ i+n ≤ j ∧ R j c) :=
  Silent.history w h

end

theorem planPairedWith (w : InitialWorld) [Kernel.Proofs.NetworkConfig]
    {v : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat} {b : PlatformState} {P : Check} {H R : Resume.Post}
    (path : Silent.Plan w e sig P i b R) (start : H i b)
    (step : ∀ {k : Nat} {a d : PlatformState} {obs : StepObs}, Edge e sig k a d obs → P k a d obs →
      H k a → BootPair.ModelReplay v e sig k a ∧ H (k+1) d) :
    Silent.Plan w e sig (BootPair.Paired v e sig P) i b (fun j c => R j c ∧ H j c) :=
  Silent.paired w path start step

end W

variable [Kernel.Proofs.NetworkConfig]

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}

instance safeCheckStep : Safe w e sig (NicBar.AqPath.CheckStep w e sig) :=
  ⟨fun edge q => Safe.good (P := FlowCert.Guarded w e sig) edge q.1.1⟩
instance safeControl : Safe w e sig (NicBar.ControlChecked w e sig) :=
  ⟨fun edge q => Safe.good (P := FlowCert.Guarded w e sig) edge q.1⟩
end

theorem lift (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (P : Check) (i : Nat)
    (b : PlatformState) (R : Resume.Post) [Safe w e sig P] (h : Resume.Plan e sig P i b R) :
    Silent.Plan w e sig P i b R :=
  Plan.ofSafe (w := w) h

theorem liftCost (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (P : Check)
    (n i : Nat) (b : PlatformState) (R : Resume.Post) [Safe w e sig P]
    (h : Resume.PlanCost e sig P n i b R) : Silent.PlanCost w e sig P n i b R :=
  PlanCost.ofSafe (w := w) h

theorem downCost (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (P : Check)
    (n i : Nat) (b : PlatformState) (R : Resume.Post) (h : Silent.PlanCost w e sig P n i b R) :
    Resume.PlanCost e sig P n i b R :=
  Resume.PlanCost.map h fun _ _ _ _ _ s => s.1

end Kernel.Proofs.Direct.RunIngress.Silent

namespace Kernel.Proofs.Direct.RunIngress.Silent.Checked.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open Kernel.Proofs.Direct.RunGuardCold Kernel.Proofs.Direct.NicAdmin.Submit Kernel.Proofs.Direct.NicExec.AttrReturn
open scoped X86.Machine.Hardware
set_option autoImplicit false

variable [Kernel.Proofs.NetworkConfig]

structure AttrCaller (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b x : PlatformState) (l : Nat) (d : PlatformState) (t : Nat) (c : PlatformState) : Prop
    extends AdminPrefix w e sig b t c where
  caller : AdminCaller w e sig b t c
  request : AtRequest w e sig x.cpu.GPR l d t c
  prior : NicExec.BeforePost e sig b t c
  clear : RunService.ClearCq c.cpu.external
  command : c.nic.dev.ctrl.adminTail = none ∧ c.nic.dev.adminHead = 1
  launch : Silent.PlanCost w e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 116 t c
    (fun k y => SecondPoll w e sig b 0x123fd58 0x123ff18 0x2099ce t c k y ∧
      InitialRing y ∧ y.nic.dev.ctrl.disabled = false)

end Kernel.Proofs.Direct.RunIngress.Silent.Checked.RunGuardCold

namespace Kernel.Proofs.Direct.RunIngress.Silent.Rule
open Lean Meta Elab Command

private def resume := `Kernel.Proofs.Direct.Resume
private def silent := `Kernel.Proofs.Direct.RunIngress.Silent
private def direct := `Kernel.Proofs.Direct

private def wTable : List (Name × Name) :=
  [(resume ++ `Plan.here, `W.Plan.here),
   (resume ++ `Plan.bind, `W.Plan.bind),
   (resume ++ `Plan.weaken, `W.Plan.weaken),
   (resume ++ `Plan.map, `W.Plan.map),
   (resume ++ `PlanCost.here, `W.PlanCost.here),
   (resume ++ `PlanCost.bind, `W.PlanCost.bind),
   (resume ++ `PlanCost.weaken, `W.PlanCost.weaken),
   (resume ++ `PlanCost.map, `W.PlanCost.map),
   (resume ++ `PlanCost.plan, `W.PlanCost.plan),
   (resume ++ `PlanCost.history, `W.PlanCost.history),
   (direct ++ `BootPair.planPairedWith, `W.planPairedWith),
   (direct ++ `BootPair.costPairedWith, `W.costPairedWith)]

private def guards : List Name :=
  [direct ++ `NicBar.ownerGuardAt, direct ++ `NicBar.groupGuardAt,
   direct ++ `NicBar.payloadGuardAt, direct ++ `NicBar.Empty.loadGuard]
private def loadPlan := direct ++ `NicAdmin.LoadSite.planPC

private def structs : List Name := [direct ++ `RunGuardCold.AttrCaller]
private def unfolds : List Name := [direct ++ `Assembly.Slice.AdminPath]

private def registry := `Kernel.Proofs.Registry

private def owned (ns n : Name) : Bool :=
  (direct.isPrefixOf n && !resume.isPrefixOf n && !silent.isPrefixOf n &&
    !(direct ++ `RunIngress.Mute).isPrefixOf n) ||
    (`_private.Kernel.Proofs).isPrefixOf n || (ns != silent && registry.isPrefixOf n)

def checkedName (ns : Name) (n : Name) : Name :=
  if direct.isPrefixOf n then n.replacePrefix direct (ns ++ `Checked)
  else if registry.isPrefixOf n then n.replacePrefix `Kernel.Proofs (ns ++ `Checked ++ `Top)
  else
    let rest := ((n.components.dropWhile fun c => !c.isNum).drop 1).foldl (· ++ ·) Name.anonymous
    if direct.isPrefixOf rest then rest.replacePrefix direct (ns ++ `Checked ++ `Private)
    else ns ++ `Checked ++ `Private ++ rest

private partial def planish (seen : IO.Ref (NameMap Bool)) (n : Name) : MetaM Bool := do
  if n == resume ++ `Plan || n == resume ++ `PlanCost then return true
  if let some r := (← seen.get).find? n then return r
  seen.modify (·.insert n false)
  let some info := (← getEnv).find? n | return false
  let deps : Array Name ← match info with
    | .defnInfo d => pure (d.type.getUsedConstants ++ d.value.getUsedConstants)
    | .inductInfo d => do
      let mut acc := d.type.getUsedConstants
      for c in d.ctors do
        if let some ci := (← getEnv).find? c then acc := acc ++ ci.type.getUsedConstants
      pure acc
    | _ => pure #[]
  let mut r := false
  for d in deps do
    if d != n then
      if ← planish seen d then
        r := true
        break
  seen.modify (·.insert n r)
  return r

private def planishExpr (seen : IO.Ref (NameMap Bool)) (e : Expr) : MetaM Bool :=
  e.getUsedConstants.anyM (planish seen)

private def needsRecheck (ns : Name) (seen : IO.Ref (NameMap Bool)) (c : Name) : MetaM Bool := do
  unless owned ns c do return false
  let some (.thmInfo d) := (← getEnv).find? c | return false
  planishExpr seen d.type

private def worldIndex (type : Expr) : MetaM (Option Nat) :=
  forallTelescope type fun xs _ => do
    for k in [0:xs.size] do
      if (← inferType xs[k]!).isConstOf ``Kernel.Spec.World.InitialWorld then return some k
    return none

private def planArgs (t : Expr) : Option (Bool × Array Expr) :=
  if t.isAppOfArity (resume ++ `Plan) 6 then some (false, t.getAppArgs)
  else if t.isAppOfArity (resume ++ `PlanCost) 7 then some (true, t.getAppArgs)
  else none

-- The silent plan carries the configuration through its execution invariant.
-- Mute plans only describe a write log and have no such parameter.
private partial def configPrefix : Expr → Nat
  | .forallE _ t b _ =>
    if t.isConstOf ``Kernel.Proofs.NetworkConfig then 1
    else match configPrefix b with
      | 0 => 0
      | n => n+1
  | _ => 0

private def planConst (ns suffix : Name) : MetaM Expr := do
  let f := mkConst (ns ++ suffix)
  if ns != silent then return f
  return mkApp f (← synthInstance (mkConst ``Kernel.Proofs.NetworkConfig))

-- A generic source lemma can acquire a configuration when its plan is strengthened.
private def withPlanConfig (ns : Name) (type : Expr) (k : MetaM (Expr × Expr)) :
    MetaM (Expr × Expr) := do
  if ns != silent || configPrefix type != 0 then return ← k
  withLocalDecl `config .instImplicit (mkConst ``Kernel.Proofs.NetworkConfig) fun cfg => do
    let (type, value) ← k
    return (← mkForallFVars #[cfg] type, ← mkLambdaFVars #[cfg] value)

private def checkedConst (ns c : Name) (us : List Level) : MetaM Expr := do
  let target := checkedName ns c
  let f := mkConst target us
  if ns == silent && configPrefix (← getConstInfo c).type == 0 &&
      configPrefix (← getConstInfo target).type == 1 then
    return mkApp f (← synthInstance (mkConst ``Kernel.Proofs.NetworkConfig))
  return f

mutual
private partial def trConst (ns : Name) (seen : IO.Ref (NameMap Bool)) (wv : Expr) (c : Name)
    (us : List Level) : MetaM Expr := do
  if c == resume ++ `Plan then return mkApp (← planConst ns `Plan) wv
  if c == resume ++ `PlanCost then return mkApp (← planConst ns `PlanCost) wv
  if let some (_, t) := wTable.find? (·.1 == c) then
    -- BootPair already receives the configuration as its first argument.
    if (direct ++ `BootPair).isPrefixOf c then
      return mkApp (mkConst (ns ++ t)) wv
    return mkApp (← planConst ns t) wv
  if ns == silent && structs.any (fun s => s.isPrefixOf c) then
    if (← getEnv).contains (checkedName ns c) then return mkConst (checkedName ns c) us
  if ← needsRecheck ns seen c then
    recheck ns seen c
    let some ci := (← getEnv).find? c | throwError "silent: missing {c}"
    let f ← checkedConst ns c us
    if (← worldIndex ci.type).isNone then return mkApp f wv
    return f
  return mkConst c us

private partial def tr (ns : Name) (seen : IO.Ref (NameMap Bool)) (wv : Expr)
    (cache : IO.Ref (Std.HashMap Expr Expr)) (e : Expr) : MetaM Expr := do
  if let some r := (← cache.get)[e]? then return r
  let r ← match e with
    | .const c us => trConst ns seen wv c us
    | .app .. => do
      match e.getAppFn with
      | .const c us =>
        if c == loadPlan && ns == silent then
          let gi ← forallTelescope (← getConstInfo c).type fun xs _ => do
            let mut r := xs.size
            for k in [0:xs.size] do
              if (← xs[k]!.fvarId!.getUserName) == `guard then r := k
            return r
          let args := e.getAppArgs
          if gi < args.size then
            if let .const gc gus := args[gi]!.getAppFn then
              if guards.contains gc then
                let mut args' := #[]
                for a in args do args' := args'.push (← tr ns seen wv cache a)
                let g' := mkAppN (← checkedConst ns gc gus)
                  (← args[gi]!.getAppArgs.mapM (tr ns seen wv cache))
                return mkAppN (← trConst ns seen wv c us) (args'.set! gi g')
          return mkApp (← tr ns seen wv cache e.appFn!) (← tr ns seen wv cache e.appArg!)
        else if unfolds.contains c then
          let some info := (← getEnv).find? c | throwError "silent: missing {c}"
          tr ns seen wv cache ((info.instantiateValueLevelParams! us).beta e.getAppArgs)
        else
          return mkApp (← tr ns seen wv cache e.appFn!) (← tr ns seen wv cache e.appArg!)
      | _ => return mkApp (← tr ns seen wv cache e.appFn!) (← tr ns seen wv cache e.appArg!)
    | .lam n t b bi => return .lam n (← tr ns seen wv cache t) (← tr ns seen wv cache b) bi
    | .forallE n t b bi => return .forallE n (← tr ns seen wv cache t) (← tr ns seen wv cache b) bi
    | .letE n t v b nd =>
      return .letE n (← tr ns seen wv cache t) (← tr ns seen wv cache v) (← tr ns seen wv cache b) nd
    | .mdata m b => return .mdata m (← tr ns seen wv cache b)
    | .proj s i b =>
      let s' := if ns == silent && structs.contains s then checkedName ns s else s
      return .proj s' i (← tr ns seen wv cache b)
    | _ => pure e
  cache.modify (·.insert e r)
  return r

private partial def shortcut (ns : Name) (seen : IO.Ref (NameMap Bool)) (c : Name) (d : TheoremVal)
    (idx : Nat) : MetaM (Option (Expr × Expr)) := do
  let plain ← forallTelescope d.type fun _ body => pure (planArgs body).isSome
  unless plain do return none
  let type ← forallBoundedTelescope d.type (some (max (idx+1) (configPrefix d.type))) fun ys rest => do
    let cache ← IO.mkRef {}
    mkForallFVars ys (← tr ns seen ys[idx]! cache rest)
  forallTelescope type fun xs body => do
    let wv := xs[idx]!
    let params := if ns == silent then 2 else 1
    let cost := body.isAppOfArity (ns ++ `PlanCost) (7+params)
    unless cost || body.isAppOfArity (ns ++ `Plan) (6+params) do return none
    let mut lowered := #[]
    for x in xs do
      let t ← inferType x
      if t.getUsedConstants.any (fun n => n == ns ++ `Plan || n == ns ++ `PlanCost ||
          structs.any (fun s => checkedName ns s == n)) then
        let some low ← forallTelescope t fun zs inner => do
            if inner.isAppOfArity (ns ++ `Plan) (6+params) then
              return some (← mkLambdaFVars zs
                (mkAppN (mkConst (ns ++ `down)) (inner.getAppArgs.push (mkAppN x zs))))
            if inner.isAppOfArity (ns ++ `PlanCost) (7+params) then
              return some (← mkLambdaFVars zs
                (mkAppN (mkConst (ns ++ `downCost)) (inner.getAppArgs.push (mkAppN x zs))))
            return none
          | return none
        lowered := lowered.push low
      else lowered := lowered.push x
    let orig := mkAppN (mkConst c (d.levelParams.map mkLevelParam)) lowered
    let origType ← whnfR (← inferType orig)
    let some (_, oargs) := planArgs origType | return none
    let cls := mkAppN (← planConst ns `Safe) #[wv, oargs[0]!, oargs[1]!, oargs[2]!]
    let some inst ← (try synthInstance? cls catch _ => pure none) | return none
    let lifted := mkAppN (← planConst ns (if cost then `liftCost else `lift))
      ((#[wv] ++ oargs).push inst |>.push orig)
    return some (type, ← mkLambdaFVars xs lifted)

private partial def recheck (ns : Name) (seen : IO.Ref (NameMap Bool)) (c : Name) : MetaM Unit := do
  let target := checkedName ns c
  if (← getEnv).contains target then return
  let some (.thmInfo d) := (← getEnv).find? c | throwError "silent: {c} is not a theorem"
  let (type, value) ←
    try
      withPlanConfig ns d.type do
        match ← worldIndex d.type with
        | none =>
          if d.value.getUsedConstants.any (fun n => n == resume ++ `Plan.segment ||
              n == resume ++ `PlanCost.segment) then
            throwError "silent: generic leaf {c}"
          withLocalDeclD `w (mkConst ``Kernel.Spec.World.InitialWorld) fun wv =>
            forallBoundedTelescope d.type (some (configPrefix d.type)) fun ys rest => do
              let cache ← IO.mkRef {}
              let type ← tr ns seen wv cache rest
              let value ← tr ns seen wv cache (d.value.beta ys)
              let params := #[wv] ++ ys
              return (← mkForallFVars params type, ← mkLambdaFVars params value)
        | some idx =>
          match ← shortcut ns seen c d idx with
          | some pair => pure pair
          | none => forallBoundedTelescope d.type (some (max (idx+1) (configPrefix d.type))) fun ys rest => do
            let cache ← IO.mkRef {}
            let wv := ys[idx]!
            let rest' ← tr ns seen wv cache rest
            let body ← tr ns seen wv cache (d.value.beta ys)
            return (← mkForallFVars ys rest', ← mkLambdaFVars ys body)
    catch ex => throwError "in {c}:\n{ex.toMessageData}"
  try
    addDecl (.thmDecl { name := target, levelParams := d.levelParams, type, value })
  catch ex =>
    throwError "silent check failed for {c}\n{ex.toMessageData}"
end

private def check (ns : Name) (id : Name) : TermElabM Unit := do
  let seen ← IO.mkRef ({} : NameMap Bool)
  let c := direct ++ id
  recheck ns seen c
  unless (← getEnv).contains (checkedName ns c) do throwError "silent: nothing produced for {c}"

elab "silent_check " id:ident : command => liftTermElabM (check silent id.getId)
elab "mute_check " id:ident : command => liftTermElabM (check (direct ++ `RunIngress.Mute) id.getId)

elab "silent_override " id:ident " := " t:term : command => liftTermElabM do
  let ns := silent
  let seen ← IO.mkRef ({} : NameMap Bool)
  let c := direct ++ id.getId
  let some (.thmInfo d) := (← getEnv).find? c | throwError "silent: {c} is not a theorem"
  let some idx ← worldIndex d.type | throwError "silent: no world in {c}"
  let type ← forallBoundedTelescope d.type (some (max (idx+1) (configPrefix d.type))) fun ys rest => do
    let cache ← IO.mkRef {}
    mkForallFVars ys (← tr ns seen ys[idx]! cache rest)
  let value ← forallTelescope type fun xs body => do
    let v ← Term.elabTermEnsuringType t body
    Term.synthesizeSyntheticMVarsNoPostponing
    mkLambdaFVars xs (← instantiateMVars v)
  if value.hasMVar || value.hasSorry then throwError "silent: incomplete override for {c}"
  addDecl (.thmDecl { name := checkedName ns c, levelParams := d.levelParams, type, value })

end Kernel.Proofs.Direct.RunIngress.Silent.Rule
