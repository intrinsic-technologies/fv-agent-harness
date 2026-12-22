import Harness.Proofs.IrqCoreDeferred
import Lean

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768

namespace JobChannel.HTTPS.Agent.Low.Vmx
open IrqSlice (ICpu)

def Slice.Effect (s t : ICpu) : Prop := t.VMX_Operation_Mode = s.VMX_Operation_Mode
theorem Slice.Effect.same (s : ICpu) : Slice.Effect s s := rfl
theorem Slice.Effect.trans {s t u : ICpu} (h : Slice.Effect s t) (k : Slice.Effect t u) :
    Slice.Effect s u := Eq.trans k h

namespace Derive
open Lean Meta Elab Command

private def target (n : Name) : Name :=
  let s := `JobChannel.HTTPS.Agent.Low.IrqSlice
  let g := `JobChannel.HTTPS.Agent.Low.IrqGuard
  if n == ``IrqSlice.ICpu || n == ``IrqSlice.IrqBindings then n
  else if s.isPrefixOf n then n.replacePrefix s `JobChannel.HTTPS.Agent.Low.Vmx.Slice
  else if g.isPrefixOf n then n.replacePrefix g `JobChannel.HTTPS.Agent.Low.Vmx.Guard
  else if s.isPrefixOf (privateToUserName n) || g.isPrefixOf (privateToUserName n) then
    `JobChannel.HTTPS.Agent.Low.Vmx.Aux ++ n
  else n

private def translate (e : Expr) : Expr :=
  e.replace fun x => do
    let .const n ls := x | none
    let m := target n
    guard (m != n)
    return .const m ls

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

elab "check_vmx_instruction" : command =>
  liftTermElabM <| recheck
    ``IrqGuard.Checked.JobChannel.HTTPS.Agent.Low.IrqTransport.ordinaryAction

end Derive
end JobChannel.HTTPS.Agent.Low.Vmx
