import Lean
import Kernel.Proofs.FamilyForkTameCore

namespace Kernel.Proofs.Direct.SlotModel.ForkTame
open Lean Elab Command
set_option autoImplicit false

private def tameChecked (n : Name) : Name :=
  if (`Kernel.Proofs.Direct).isPrefixOf n then
    n.replacePrefix `Kernel.Proofs.Direct `Kernel.Proofs.Direct.SlotModel.ForkTame.Checked
  else `Kernel.Proofs.Direct.SlotModel.ForkTame.Local ++ n

private def owned (n : Name) : Bool :=
  (`Kernel.Proofs.Direct).isPrefixOf n || (`_private.Kernel.Proofs).isPrefixOf n

private def slotSite := `Kernel.Proofs.Direct.SlotModel.Site
private def slotCert := `Kernel.Proofs.Direct.SlotModel.Cert
private def slotTrack := `Kernel.Proofs.Direct.SlotModel.HighCert.FTrack
private def tameTrack := `Kernel.Proofs.Direct.SlotModel.HighCert.FTrackK

private def target (n : Name) : Bool := n == slotSite || n == slotCert || n == slotTrack

private def renamed (env : Environment) (n : Name) (us : List Level) : Option Expr := do
  guard (owned n)
  if let .str _ key := n then
    guard (!key.startsWith "_proof_")

  if (`Kernel.Proofs.Direct.SlotModel.UserCopy).isPrefixOf n then
    let site := n.replacePrefix `Kernel.Proofs.Direct.SlotModel.UserCopy `Kernel.Proofs.Direct.SlotModel.ForkTame.CopySite
    if env.contains site then return mkConst site us
  if env.contains (tameChecked n) then return mkConst (tameChecked n) us
  if n == slotSite then
    return mkConst `Kernel.Proofs.Direct.SlotModel.ForkTame.Stamped us
  if n == slotTrack then return mkConst tameTrack us
  if n == slotTrack ++ `ofDirect then return mkConst (tameTrack ++ `ofAvoid) us
  if slotTrack.isPrefixOf n then
    let name := n.replacePrefix slotTrack tameTrack
    if env.contains name then return mkConst name us
  if slotCert.isPrefixOf n then
    let name := n.replacePrefix slotCert `Kernel.Proofs.Direct.SlotModel.ForkTame.TCert
    if env.contains name then return mkConst name us
  none

private def translate (env : Environment) (e : Expr) : Expr :=
  let inserted := e.replace fun x =>
    if x.isAppOfArity `Kernel.Proofs.Direct.SlotModel.Cert.issue 5 then
      some (mkApp (mkAppN (mkConst `Kernel.Proofs.Direct.SlotModel.ForkTame.TCert.silent) x.getAppArgs)
        (mkConst `Kernel.Proofs.Direct.SlotModel.ForkTame.empty))
    else none
  inserted.replace fun x => match x with
    | .const n us => renamed env n us
    | _ => none

private def stampProof (name : Name) (type : Expr) : Option Expr := do
  let .app (.app (.const s _) pc) op := type | none
  guard (s == slotSite)
  let test := mkApp2 (mkConst `Eq.refl [.succ .zero]) (mkConst `Bool) (mkConst `Bool.false)
  return mkApp5 (mkConst `Kernel.Proofs.Direct.SlotModel.ForkTame.mark) pc op (mkConst name) test
    (mkConst `Kernel.Proofs.Registry.PC.Mx.unchanged)

private partial def certify (name : Name) : CoreM Unit := do
  let env ← getEnv
  if !owned name || (renamed env name []).isSome then return
  if slotTrack.isPrefixOf name then return
  let some (.thmInfo d) := env.find? name | return
  if !d.type.getUsedConstants.any target then return
  let leaf := stampProof name d.type
  if leaf.isNone then
    for dep in d.value.getUsedConstants do
      if let some (.thmInfo a) := env.find? dep then
        if a.type.getUsedConstants.any target then certify dep
  let env ← getEnv
  let type := translate env d.type
  let value := match leaf with
    | some proof => proof
    | none => translate env d.value
  try
    addDecl (.thmDecl { name := tameChecked name, type, value, levelParams := d.levelParams })
  catch ex =>
    throwError "Rechecking {name} over the logged copy track failed\n{ex.toMessageData}"

elab "fork_tame " id:ident : command => do
  let name := `Kernel.Proofs.Direct ++ id.getId
  liftCoreM (certify name)
  let env ← getEnv
  unless env.contains (tameChecked name) do
    throwError "Expected a slot certificate or track at {name}"

end Kernel.Proofs.Direct.SlotModel.ForkTame
