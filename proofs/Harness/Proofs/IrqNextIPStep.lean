import Harness.Proofs.IrqNextIPDecode
import Harness.Proofs.IrqNextIPWeak

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low.NextIP
open X86 X86.Machine X86.Helpers X86.Runtime Kernel.Spec.Platform Kernel.Spec.Layout
open scoped X86.Machine.Hardware

theorem Checked.X86.Helpers.Handle_Exception (L : LayoutConfig) (sb : StaticPlatformBindings)
    (tsc : BitVec 64) (valid : IrqBindings L sb) (v : Int) (la : BitVec 64) (ec : BitVec 32) :
    letI := mkStepBindings sb tsc
    PartialStable (Handle_Exception v la ec) :=
  exceptionStable L sb tsc valid v la ec

irq_next_callees X86.Helpers.Step

namespace Derive
open Lean Meta Elab Tactic

private partial def wrapper (ps : Array Expr) (g : MVarId) : MetaM Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if t.isForall || t.isLet then return ← wrapper ps (← g.intros).2
  unless t.isAppOf ``PartialWeak do return ← derive ps g
  let a := t.appArg!.consumeMData.headBeta.consumeMData
  let n := a.getAppFn.constName?.getD .anonymous
  let useRule := fun r => do
    let goals ← withReducibleAndInstances <| g.applyConst r
    goals.forM (wrapper ps)
  if !(a.getUsedConstants.contains ``Fetch_And_Execute) then
    return ← useRule ``PartialWeak.ofStable
  if let .letE _ _ value body _ := a then
    return ← wrapper ps (← g.change (mkApp t.appFn! (body.instantiate1 value)) (checkDefEq := false))
  if n == ``Bind.bind then
    let x := a.getAppArgs[a.getAppNumArgs-2]!.consumeMData.headBeta.consumeMData
    if x.isAppOf ``Fetch_And_Execute then return ← useRule ``PartialWeak.call
    if x.getUsedConstants.contains ``Fetch_And_Execute then return ← useRule ``PartialWeak.after
    if x.isAppOf ``get || x.isAppOf ``MonadState.get || x.isAppOf ``MonadStateOf.get then
      return ← useRule ``PartialWeak.inspect
    return ← useRule ``PartialWeak.bind
  if n == ``MonadExcept.tryCatch || n == ``MonadExceptOf.tryCatch then
    return ← useRule ``PartialWeak.handle
  if n == ``ite then return ← useRule ``PartialWeak.branch
  if ← isMatcher n then
    let sub ← g.change (mkApp t.appFn! a) (checkDefEq := false)
    let some gs ← splitTarget? sub | throwError "cannot split {n} in {t}"
    return ← gs.forM (wrapper ps)
  throwError "unexpected step action {n}"

elab "irq_compare_wrapper " l:ident sb:ident clock:ident valid:ident : tactic => do
  let ps ← #[l,sb,clock,valid].mapM (fun x => getFVarId x)
  liftMetaTactic fun g => do
    wrapper (ps.map mkFVar) g
    return []

end Derive

theorem step_weak (L : LayoutConfig) (sb : StaticPlatformBindings)
    (tsc : BitVec 64) (valid : IrqBindings L sb) :
    letI := mkStepBindings sb tsc
    PartialWeak X86.Helpers.Step := by
  letI := mkStepBindings sb tsc
  change PartialWeak X86.Helpers.Step
  unfold X86.Helpers.Step
  irq_compare_wrapper L sb tsc valid

end JobChannel.HTTPS.Agent.Low.NextIP
