import Harness.Proofs.IrqCoreDeferred
import Lean

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
namespace JobChannel.HTTPS.Agent.Low.IrqLocks
open IrqLatch (ICpu IrqBindings)
open X86 X86.Machine X86.Runtime X86.Helpers

def Clean {σ : Type} (s : X86.State σ) : Prop :=
  s.Event_Blocked.SMI_BLOCKED = false ∧
  s.Event_Blocked.INTR_BLOCKED = false ∧
  s.Event_Blocked.INIT_BLOCKED = false ∧
  s.Event_Blocked.VIRT_NMI_BLOCKED = false ∧
  s.IA32_DEBUGCTL = 0 ∧
  s.«MSRLIST::In_Process» = false

def Effect (s t : ICpu) : Prop := Clean s → Clean t
theorem Effect.same (s : ICpu) : Effect s s := id
theorem Effect.trans {s t u : ICpu} (h : Effect s t) (k : Effect t u) : Effect s u := k ∘ h

theorem clearMsr (s : ICpu) : Effect s {s with «MSRLIST::In_Process» := false} :=
  fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,rfl⟩

theorem effectWrite (s : ICpu) (x : BitVec 64) (value : UInt8) :
    Effect s {s with external := PhysicalMemory.write s.external x value} := Effect.same s

namespace Derive
open Lean Meta Elab Command

private def target (n : Name) : Name :=
  let s := `JobChannel.HTTPS.Agent.Low.IrqLatch
  if n == ``IrqLatch.ICpu || n == ``IrqLatch.IrqBindings then n
  else if s.isPrefixOf n then n.replacePrefix s `JobChannel.HTTPS.Agent.Low.IrqLocks
  else if s.isPrefixOf (privateToUserName n) then
    `JobChannel.HTTPS.Agent.Low.IrqLocks.Aux ++ n
  else n

private def lockUpdate (e : Expr) : Option Expr := do
  let .app (.app f (.lam _ _ val _)) _ := e | none
  guard (f.isAppOf `JobChannel.HTTPS.Agent.Low.IrqLocks.Keeps.update ||
    f.isAppOf `JobChannel.HTTPS.Agent.Low.IrqLocks.PartialKeeps.update)
  guard (val.isAppOf ``X86.State.mk)
  let some msr := val.getAppArgs[35]? | none
  guard (msr.isAppOf ``Bool.false)
  return mkApp e.appFn! (mkConst ``clearMsr)

private def translate (e : Expr) : Expr :=
  let e := e.replace fun x => do
    let .const n ls := x | none
    let m := target n
    guard (m != n)
    return .const m ls
  e.replace lockUpdate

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

elab "check_locks " ids:ident,+ : command => do
  for id in ids.getElems do
    let n ← liftCoreM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo id
    liftTermElabM <| recheck n

end Derive
end JobChannel.HTTPS.Agent.Low.IrqLocks
