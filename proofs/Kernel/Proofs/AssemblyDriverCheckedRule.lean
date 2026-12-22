import Kernel.Proofs.AssemblyDriverRule
import Kernel.Proofs.NetRunPidRule

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Checked
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule
open Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Safe
abbrev Proof := AvoidCert Driver.Protected NetRun.Pid.Checked

def Route (src dst nr : Addr) (cost : Nat) : Prop :=
  ∀ ⦃x : View⦄, x.pc = src → x.regs[8] = nr →
    Proof cost x (fun y => y.pc = dst ∧ y.regs = x.regs ∧ y.ram = x.ram)

def TailCall (pc dst : Addr) : Prop :=
  ∀ ⦃x : View⦄, x.pc = pc → Inside Inputs x.sp 8 →
    Proof 2 x (fun y => y.pc = dst ∧ y.regs = popped x ∧ y.ram = x.ram ∧ y.flags = x.flags)

end Safe

open Lean Elab Command

private def original := `Kernel.Proofs.Direct.SlotModel.SysTransition.History
private def driver := `Kernel.Proofs.Direct.SlotModel.SysTransition.Driver
private def target := `Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Checked

private def replay (env : Environment) (e : Expr) : Expr :=
  let check := fun val => mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) val
  let stores := e.replace fun t =>
    if t.isAppOfArity ``History.stamp 5 then
      some (mkApp (mkAppN (mkConst ``NetRun.Pid.stamp) t.getAppArgs) (check (mkConst ``Bool.false)))
    else if t.isAppOfArity ``History.LoaderBoundary.protectedConst 6 then
      some (mkApp (mkAppN (mkConst ``Driver.LoaderBoundary.protectedConst) t.getAppArgs)
        (check (mkConst ``Bool.true)))
    else none
  stores.replace fun t =>
    match t with
    | .const n us =>
      if n == ``History.Site then some (mkConst ``NetRun.Pid.Checked)
      else if original.isPrefixOf n then
        let dst := n.replacePrefix original target
        let base := n.replacePrefix original driver
        if env.contains dst then some (.const dst us)
        else if env.contains base then some (.const base us) else none
      else none
    | _ => none

elab "slot_driver_checked " id:ident : command => do
  let env ← getEnv
  let src := original ++ id.getId
  let name := target ++ id.getId
  let some (.thmInfo d) := env.find? src | throwError "Expected a theorem at {src}"
  let type := replay env d.type
  let value := replay env d.value
  liftCoreM (addDecl (.thmDecl { name, type, value, levelParams := d.levelParams }))

end Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Checked
