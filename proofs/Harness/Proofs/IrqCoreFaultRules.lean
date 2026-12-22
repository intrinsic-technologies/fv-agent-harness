import Harness.Proofs.IrqCoreLocks
import Harness.Proofs.IrqInputAlignment
import Harness.Proofs.IrqCoreFixed
import Lean
import Harness.Proofs.IrqCoreSliceDecode
import X86Proofs.Core.Run
import Kernel.Spec.Platform
import Harness.Proofs.IrqCoreDeferred
import Harness.Proofs.IrqCore
import Harness.Proofs.IrqCsCore
import Harness.Proofs.SchedBase
import Harness.Proofs.IrqCoreMatchedRules

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
namespace JobChannel.HTTPS.Agent.Low.IrqNoFault
open IrqLatch (ICpu IrqBindings)
open X86Proofs X86 X86.Machine X86.Runtime X86.Helpers Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware

open Lean Meta Elab Term in
elab "beforeException% " raw:term:max : term => do
  let step ← elabTerm raw none
  synthesizeSyntheticMVarsNoPostponing
  let some body ← delta? (← instantiateMVars step)
    | throwError "expected a step definition"
  let clean := body.replace fun e =>
    if e.isAppOf ``MonadExcept.tryCatch || e.isAppOf ``MonadExceptOf.tryCatch then
      some e.appFn!.appArg!
    else none
  if clean == body then throwError "expected a step exception handler"
  return clean

def _root_.JobChannel.HTTPS.Agent.Low.IrqTransport.unhandledStep [Bindings] : PartialSpecM X86.Exception ICpu Unit :=
  beforeException% (X86.Helpers.Step (σ := Uart.Bus))

irq_latch_actions IrqTransport.unhandledStep
check_locks IrqLatch.Checked.JobChannel.HTTPS.Agent.Low.IrqTransport.unhandledStep

private theorem catchSuccess {a : PartialSpecM X86.Exception ICpu Unit}
    (handler : Runtime.Error X86.Exception → PartialSpecM X86.Exception ICpu Unit)
    (k : Unit → PartialSpecM X86.Exception ICpu Unit)
    {s t : ICpu} (run : (a >>= k).run s = some (.ok (),t)) :
    (tryCatch a handler >>= k).run s = some (.ok (),t) := by
  simp only [tryCatch,tryCatchThe,MonadExceptOf.tryCatch,ExceptT.tryCatch,
    ExceptT.run,ExceptT.mk,Bind.bind,ExceptT.bind,StateT.bind,ExceptT.bindCont] at *
  cases h : a s with
  | none => rw [h] at run; contradiction
  | some v =>
    rw [h] at run
    rcases v with ⟨q,u⟩
    cases q with
    | error err =>
      change some (Except.error err,u) = some (Except.ok (),t) at run
      cases (Prod.mk.inj (Option.some.inj run)).1
    | ok => exact run

theorem step_of_attempt [Bindings] {s t : ICpu} (h : IrqTransport.unhandledStep.run s = some (.ok (),t)) :
    X86.Helpers.Step.run s = some (.ok (),t) := by
  unfold X86.Helpers.Step IrqTransport.unhandledStep at *
  simp only [partialSpecM_get_bind_run, partialSpecM_modify_bind_run,
    partialSpecM_liftTotal_modify_bind_run, X86.Concurrent_Exception.setvalid,
    X86.Default_Error_Code.assign, x86_runtime, pure_bind] at *
  exact catchSuccess _ _ h

def Effect (s t : ICpu) : Prop :=
  t.Concurrent_Exception.vector = s.Concurrent_Exception.vector ∧
  t.Double_Fault_Contributory_Exception = s.Double_Fault_Contributory_Exception
theorem Effect.same (s : ICpu) : Effect s s := ⟨rfl,rfl⟩
theorem Effect.trans {s t u : ICpu} (h : Effect s t) (k : Effect t u) : Effect s u :=
  ⟨k.1.trans h.1,k.2.trans h.2⟩

theorem clearMsr (s : ICpu) : Effect s {s with «MSRLIST::In_Process» := false} :=
  Effect.same s

theorem effectWrite (s : ICpu) (x : BitVec 64) (value : UInt8) :
    Effect s {s with external := PhysicalMemory.write s.external x value} := Effect.same s

namespace Derive
open Lean Meta Elab Command

private def target (n : Name) : Name :=
    let s := `JobChannel.HTTPS.Agent.Low.IrqLocks
    if s.isPrefixOf n then n.replacePrefix s `JobChannel.HTTPS.Agent.Low.IrqNoFault
    else if s.isPrefixOf (privateToUserName n) then
      `JobChannel.HTTPS.Agent.Low.IrqNoFault.Aux ++ n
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

elab "check_no_fault " ids:ident,+ : command => do
  for id in ids.getElems do
    let n ← liftCoreM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo id
    liftTermElabM <| recheck n

end Derive
end JobChannel.HTTPS.Agent.Low.IrqNoFault
