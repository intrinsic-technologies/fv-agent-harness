import Lean
import Kernel.Proofs.RegistryPCMx
import Kernel.Proofs.UserFaultGuardRoute
import Kernel.Proofs.TrapLandingGuardedCopy

namespace Kernel.Proofs.Registry.PC.Fault
open Lean Elab Command
set_option autoImplicit false

abbrev Proof := Direct.LoaderBoundary.AvoidCert Direct.SlotModel.FaultDispatch.Journal.Keep
  (PC.Site PC.Mx.Fixed)

abbrev Landing := Direct.LoaderBoundary.AvoidCert Direct.SlotModel.LoaderBoundary.Protected
  (PC.Site Direct.SlotModel.TrapLanding.Debug.Logged.Site)

structure Rule where
  base : Name
  site : Name
  proof : Name
  proofNew : Name
  siteNew : Expr
  stamp : Expr → Expr → Expr → Expr
  leaves : List (Name × Nat) := []

private def owned (n : Name) : Bool :=
  (`Kernel.Proofs.Direct).isPrefixOf n || (`_private.Kernel.Proofs).isPrefixOf n

private def checkedOf (r : Rule) (n : Name) : Name :=
  if (`Kernel.Proofs.Direct).isPrefixOf n then n.replacePrefix `Kernel.Proofs.Direct r.base
  else r.base ++ `Local ++ n

private def target (r : Rule) (n : Name) : Bool := n == r.site || n == r.proof

private partial def reaches (r : Rule) (env : Environment) (seen : List Name) (n : Name) : Bool :=
  if target r n then true
  else if seen.contains n || !owned n then false
  else match env.find? n with
    | some (.defnInfo d) =>
      (d.type.getUsedConstants ++ d.value.getUsedConstants).any (reaches r env (n :: seen))
    | _ => false

private def renamed (r : Rule) (env : Environment) (n : Name) (us : List Level) : Option Expr := do
  guard (owned n)
  if let .str _ key := n then
    guard (!key.startsWith "_proof_")
  if env.contains (checkedOf r n) then return mkConst (checkedOf r n) us
  if n == r.site then return r.siteNew
  if n == r.proof then return mkConst r.proofNew us
  if r.leaves.any (·.1 == n) then return mkConst n us
  none

private def leafApp (r : Rule) (x : Expr) : Option Expr := do
  let .const f _ := x.getAppFn | none
  let (_,arity) ← r.leaves.find? (·.1 == f)
  guard (x.getAppNumArgs == arity)
  let args := x.getAppArgs
  return r.stamp args[0]! args[1]! x

private def translate (r : Rule) (env : Environment) (e : Expr) : Expr :=
  e.replace fun x => match leafApp r x with
    | some y => some y
    | none => match x with
      | .const n us => renamed r env n us
      | _ => none

private def stampProof (r : Rule) (name : Name) (type : Expr) : Option Expr := do
  let .app (.app (.const s _) pc) op := type | none
  guard (s == r.site)
  return r.stamp pc op (mkConst name)

private partial def certify (r : Rule) (name : Name) : CoreM Unit := do
  let env ← getEnv
  if !owned name || (renamed r env name []).isSome then return
  match env.find? name with
  | some (.defnInfo d) =>
    if !reaches r env [] name || target r name then return
    for dep in d.type.getUsedConstants ++ d.value.getUsedConstants do
      certify r dep
    let env ← getEnv
    let dv : DefinitionVal := { d with
      name := checkedOf r name
      type := translate r env d.type
      value := translate r env d.value
      all := [checkedOf r name] }
    try
      addDecl (.defnDecl dv)
    catch ex =>
      throwError "Stamping {name} failed\n{ex.toMessageData}"
  | some (.thmInfo d) =>
    if !d.type.getUsedConstants.any (reaches r env []) then return
    let leaf := stampProof r name d.type
    for dep in d.type.getUsedConstants do
      certify r dep
    if leaf.isNone then
      for dep in d.value.getUsedConstants do
        if let some (.thmInfo a) := env.find? dep then
          if a.type.getUsedConstants.any (reaches r env []) then certify r dep
        else certify r dep
    let env ← getEnv
    let type := translate r env d.type
    let value := match leaf with
      | some proof => proof
      | none => translate r env d.value
    try
      addDecl (.thmDecl { name := checkedOf r name, type, value, levelParams := d.levelParams })
    catch ex =>
      throwError "Stamping {name} failed\n{ex.toMessageData}"
  | _ => return

private def falseTest : Expr :=
  mkApp2 (mkConst `Eq.refl [.succ .zero]) (mkConst `Bool) (mkConst `Bool.false)

def faultRule : Rule where
  base := `Kernel.Proofs.Registry.PC.Fault.Checked
  site := `Kernel.Proofs.Direct.SlotModel.Site
  proof := `Kernel.Proofs.Direct.SlotModel.FaultDispatch.Journal.Block
  proofNew := `Kernel.Proofs.Registry.PC.Fault.Proof
  siteNew := mkApp (mkConst `Kernel.Proofs.Registry.PC.Site) (mkConst `Kernel.Proofs.Registry.PC.Mx.Fixed)
  stamp pc op site := mkApp5 (mkConst `Kernel.Proofs.Registry.PC.Mx.mark) pc op site falseTest
    (mkConst `Kernel.Proofs.Registry.PC.Mx.unchanged)

def landingRule : Rule where
  base := `Kernel.Proofs.Registry.PC.Fault.Land
  site := `Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Logged.Site
  proof := `Kernel.Proofs.Direct.SlotModel.TrapLanding.Protection.Block
  proofNew := `Kernel.Proofs.Registry.PC.Fault.Landing
  siteNew := mkApp (mkConst `Kernel.Proofs.Registry.PC.Site)
    (mkConst `Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Logged.Site)
  stamp pc op site := mkApp5 (mkConst `Kernel.Proofs.Registry.PC.stamp)
    (mkConst `Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Logged.Site) pc op site falseTest
  leaves := [(`Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Logged.standard,4),
    (`Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Logged.ist,4)]

elab "fault_mx " id:ident : command => do
  let name := `Kernel.Proofs.Direct ++ id.getId
  liftCoreM (certify faultRule name)
  unless (← getEnv).contains (checkedOf faultRule name) do
    throwError "Expected a fault_dispatch certificate at {name}"

elab "landing_pc " id:ident : command => do
  let name := `Kernel.Proofs.Direct ++ id.getId
  liftCoreM (certify landingRule name)
  unless (← getEnv).contains (checkedOf landingRule name) do
    throwError "Expected a trap landing certificate at {name}"

end Kernel.Proofs.Registry.PC.Fault
