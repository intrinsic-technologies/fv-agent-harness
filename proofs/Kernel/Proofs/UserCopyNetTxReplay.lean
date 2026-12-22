import Kernel.Proofs.UserCopyNetTxRoute
import Kernel.Proofs.UserCopyReplay

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.CopyRoute
open X86.Machine Kernel.Spec
open StackCopy (mxField)
set_option autoImplicit false

def Skip (pc : Addr) : Prop :=
  (pc ≠ 0x205b90 ∧ pc ≠ 0x202310) ∧ additional pc = false

theorem Skip.atSite (pc : Addr) (old : pc ≠ 0x205b90 ∧ pc ≠ 0x202310)
    (check : additional pc = false) : Skip pc := ⟨old,check⟩

theorem Skip.stamp {pc : Addr} {op : Form} (ok : Skip pc)
    (book : (fun s => mxField (op.book s)) = mxField) : Stamp False pc op :=
  ⟨ok.1.1,ok.1.2,book,fun h => Bool.false_ne_true (ok.2.symm.trans h)⟩

theorem Stamp.atSite {B : Prop} {pc : Addr} {op : Form}
    (first : pc = 0x205b90 → B) (close : pc = KernelLinkMap.pinned.execCloexecPc → B)
    (book : (fun s => mxField (op.book s)) = mxField)
    (check : additional pc = false) : Stamp B pc op :=
  ⟨first,close,book,fun h => False.elim (Bool.false_ne_true (check.symm.trans h))⟩

end Kernel.Proofs.Direct.SlotModel.StackOnly.CopyRoute

namespace Kernel.Proofs.CopyReplay.Tx
open Lean Elab Command Direct.SlotModel.StackOnly
set_option autoImplicit false

private def old := `Kernel.Proofs.Direct.SlotModel.StackOnly.RxRoute
private def fresh := `Kernel.Proofs.Direct.SlotModel.StackOnly.CopyRoute
private def dst := `Kernel.Proofs.CopyNetTx
private def filterNs := `Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
private def macNs := `Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Mac

private def mapped (env : Environment) (n : Name) : Option Name := do
  let target := if old.isPrefixOf n then n.replacePrefix old fresh else dst ++ n
  guard (env.contains target)
  return target

private def check : Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.false)

private def skipPC (t : Expr) : Option Expr := do
  guard (t.isAppOfArity ``And 2)
  let left := t.getAppArgs[0]!
  let right := t.getAppArgs[1]!
  guard (left.isAppOfArity ``Ne 3 && right.isAppOfArity ``Ne 3)
  let pc := left.getAppArgs[1]!
  guard (pc.isBVar && pc == right.getAppArgs[1]!)
  let a := left.appArg!
  let b := right.appArg!
  guard (a.isAppOfArity ``OfNat.ofNat 3 && b.isAppOfArity ``OfNat.ofNat 3)
  guard (a.getAppArgs[1]! == mkRawNatLit 0x205b90 && b.getAppArgs[1]! == mkRawNatLit 0x202310)
  return pc

private def stamp (x : Expr) : Option Expr := do
  if x.isAppOfArity ``RxRoute.Away.fixed 6 then
    return mkApp (mkAppN (mkConst ``CopyRoute.Away.fixed) x.getAppArgs) check
  if x.isAppOfArity ``RxRoute.Stamp.mk 6 then
    let args := x.getAppArgs
    let pc := args[1]!
    if pc.isBVar then
      let fst := args[3]!
      let arg ← match fst with
        | .proj _ _ p => some p
        | .app _ p => some p
        | _ => none
      return mkApp4 (mkConst ``CopyRoute.Skip.stamp) pc args[2]! arg args[5]!
    return mkApp (mkAppN (mkConst ``CopyRoute.Stamp.atSite) args) check
  let pc ← skipPC x
  return mkApp (mkConst ``CopyRoute.Skip) pc

private def pcIndex (t : Expr) (i : Nat) : Option Nat := do
  let mut body := t
  for j in [:i] do
    guard body.isForall
    if j+1 == i then
      let pc ← skipPC body.bindingDomain!
      return j - 1 - pc.bvarIdx!
    body := body.bindingBody!
  none

private def callAt (env : Environment) (caller : Name) (x : Expr) : Option Expr := do
  guard x.isApp
  let fn := x.getAppFn
  let count := x.getAppNumArgs
  let pcIdx ← if fn.isBVar then do
      guard (macNs.isPrefixOf caller && count == 12)
      let .const load _ := x.getAppArgs[10]!.getAppFn | none
      guard ((`Kernel.Proofs.Direct.SlotModel.EgressRun.Filter).isPrefixOf load)
      pure 2
    else do
      let .const name _ := fn | none
      guard (filterNs.isPrefixOf name)
      let some info := env.find? name | none
      pcIndex info.type count
  let pc := x.getAppArgs[pcIdx]!
  let arg := x.appArg!
  guard (!arg.isBVar)
  return mkApp x.appFn! (mkApp3 (mkConst ``CopyRoute.Skip.atSite) pc arg check)

private def translate (env : Environment) (n : Name) (x : Expr) : Expr :=
  let x := x.replace stamp

  let x := x.replace (callAt env n)
  let x := x.replace fun t => do
    guard (t.isApp && !t.appArg!.isAppOf ``CopyRoute.Skip.atSite)
    callAt env n t
  x.replace fun t => do
    let .const src us := t | none
    return mkConst (← mapped env src) us

private partial def visit (n : Name) : StateRefT NameSet CoreM Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let env ← getEnv
  if (mapped env n).isSome then return
  let some d := env.find? n | return
  let deps := match d with
    | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
    | .thmInfo v => v.type.getUsedConstants
    | _ => #[]
  for c in deps do
    if (`Kernel.Proofs).isPrefixOf c || (`_private.Kernel.Proofs).isPrefixOf c then visit c
  let env ← getEnv
  unless deps.any fun c => (mapped env c).isSome do return
  let name := dst ++ n
  try
    match d with
    | .defnInfo v =>
      addDecl (.defnDecl { name, levelParams := v.levelParams, type := translate env n v.type,
                           value := translate env n v.value, hints := v.hints, safety := v.safety })
    | .thmInfo v =>
      for c in v.value.getUsedConstants do
        if (`Kernel.Proofs).isPrefixOf c || (`_private.Kernel.Proofs).isPrefixOf c then visit c
      let env ← getEnv
      addDecl (.thmDecl { name, levelParams := v.levelParams, type := translate env n v.type,
                          value := translate env n v.value })
    | _ => pure ()
  catch ex =>
    throwError "TX certificate recheck failed at {n}\n{ex.toMessageData}"

elab "copy_tx_cert " roots:ident+ : command => do
  liftCoreM do
    discard <| (roots.forM fun r => visit r.getId).run {}
    for r in roots do
      unless (← getEnv).contains (dst ++ r.getId) do
        throwError "No checked TX certificate at {r.getId}"

end Kernel.Proofs.CopyReplay.Tx
