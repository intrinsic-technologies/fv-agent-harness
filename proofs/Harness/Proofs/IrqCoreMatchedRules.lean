import Harness.Proofs.IrqCoreLocks

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
namespace JobChannel.HTTPS.Agent.Low.IrqMatched
open IrqLatch (ICpu IrqBindings)
open X86 X86.Machine X86.Runtime X86.Helpers

def Clean {σ : Type} (s : X86.State σ) : Prop :=
  s.Debug_Breakpoint_Trap_Detected = false → s.Debug_Breakpoints_Matched = 0

def Effect (s t : ICpu) : Prop := Clean s → Clean t
theorem Effect.same (s : ICpu) : Effect s s := id
theorem Effect.trans {s t u : ICpu} (h : Effect s t) (k : Effect t u) : Effect s u := k ∘ h

theorem clearMsr (s : ICpu) : Effect s {s with «MSRLIST::In_Process» := false} :=
  Effect.same s

theorem effectWrite (s : ICpu) (x : BitVec 64) (value : UInt8) :
    Effect s {s with external := PhysicalMemory.write s.external x value} := Effect.same s

theorem zeroMask (s : ICpu) : Effect s {s with Debug_Breakpoints_Matched := 0} :=
  fun _ _ => rfl

namespace Derive
open Lean Meta Elab Command

private def target (n : Name) : Name :=
  let s := `JobChannel.HTTPS.Agent.Low.IrqLocks
  if s.isPrefixOf n then n.replacePrefix s `JobChannel.HTTPS.Agent.Low.IrqMatched
  else if s.isPrefixOf (privateToUserName n) then
    `JobChannel.HTTPS.Agent.Low.IrqMatched.Aux ++ n
  else n

private def update (e : Expr) : Option Expr := do
  let .app (.app f (.lam _ _ val _)) _ := e | none
  guard (f.isAppOf `JobChannel.HTTPS.Agent.Low.IrqMatched.Keeps.update)
  guard (val.isAppOf ``X86.State.mk)
  return val

private def latch (e : Expr) : Option Expr := do
  if e.isAppOf `JobChannel.HTTPS.Agent.Low.IrqMatched.Keeps.bind then
    let args := e.getAppArgs
    let some h := args[5]? | none
    let f ← update h
    let some flag := f.getAppArgs[10]? | none
    let .lam _ _ body _ := e.appArg! | none
    let k := body.instantiate1 (mkConst ``Unit.unit)
    guard (k.isAppOf `JobChannel.HTTPS.Agent.Low.IrqMatched.Keeps.bind)
    if flag.isAppOf ``Bool.true then
      let some test := k.getAppArgs[5]? | none
      let some lt := test.find? (fun x => x.isAppOf ``LT.lt) | none
      return mkApp (mkConst `JobChannel.HTTPS.Agent.Low.IrqMatched.note) lt.appFn!.appArg!
    guard (flag.isAppOf ``Bool.false)
    let some cont := k.getAppArgs[4]? | none
    return mkApp2 (mkConst `JobChannel.HTTPS.Agent.Low.IrqMatched.clearThen) cont k.appArg!
  let f ← update e
  let some mask := f.getAppArgs[11]? | none
  guard (!mask.isAppOf ``X86.State.Debug_Breakpoints_Matched)
  return mkApp e.appFn! (mkConst ``zeroMask)

private def translate (e : Expr) : Expr :=
  let e := e.replace fun x => do
    let .const n ls := x | none
    let m := target n
    guard (m != n)
    return .const m ls
  e.replace latch

private partial def recheck (n : Name) : MetaM Unit := do
  let name := target n
  if name == n || (← getEnv).contains name then return
  let ci ← getConstInfo n
  let some body := ci.value? true | throwError "missing decoder proof {n}"
  ci.type.getUsedConstants.forM recheck
  body.getUsedConstants.forM recheck
  let type := translate ci.type
  let value := translate body
  let levelParams := ci.levelParams
  match ci with
  | .thmInfo _ => addDecl (.thmDecl {name, levelParams, type, value})
  | .defnInfo d =>
    addDecl (.defnDecl {name, levelParams, type, value, hints := d.hints, safety := .safe})
  | _ => throwError "unexpected decoder declaration {n}"

elab "check_matched " ids:ident,+ : command => do
  for id in ids.getElems do
    let n ← liftCoreM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo id
    liftTermElabM <| recheck n

end Derive
end JobChannel.HTTPS.Agent.Low.IrqMatched
