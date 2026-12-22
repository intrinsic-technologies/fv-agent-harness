import Lean
import Kernel.Proofs.LoaderBoundaryGuards

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Safe
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxHeartbeats 300000

abbrev Proof := AvoidCert SlotModel.LoaderBoundary.Protected SlotModel.Site

theorem Cert.bind {x : View} {Q R : View → Prop} {n m : Nat}
    (h : Proof n x Q) (next : ∀ y, Q y → Proof m y R) : Proof (n+m) x R :=
  h.bind next

theorem Cert.weaken {x : View} {Q R : View → Prop} {n : Nat}
    (h : Proof n x Q) (f : ∀ y, Q y → R y) : Proof n x R :=
  h.weaken f

def Route (src dst nr : Addr) (cost : Nat) : Prop :=
  ∀ ⦃x : View⦄, x.pc = src → x.regs[8] = nr →
    Proof cost x (fun y => y.pc = dst ∧ y.regs = x.regs ∧ y.ram = x.ram)

def TailCall (pc dst : Addr) : Prop :=
  ∀ ⦃x : View⦄, x.pc = pc → Inside Inputs x.sp 8 →
    Proof 2 x (fun y => y.pc = dst ∧ y.regs = popped x ∧ y.ram = x.ram ∧ y.flags = x.flags)

open Lean Elab Command
private def srcName := `Kernel.Proofs.Direct.SlotModel.SysTransition
private def dstName := `Kernel.Proofs.Direct.SlotModel.SysTransition.Safe
private def slotName := `Kernel.Proofs.Direct.SlotModel

private def strengthen (env : Environment) (e : Expr) : Expr :=
  let p := mkConst ``SlotModel.LoaderBoundary.Protected
  let site := mkConst ``SlotModel.Site
  let nil := mkLambda `q .default (mkConst ``Direct.Sample) (mkApp (mkConst ``Avoids.nil) p)
  let annotated := e.replace fun t =>
    if t.isAppOfArity ``SlotModel.Cert.issue 8 then some (mkApp t nil) else none
  annotated.replace fun t =>
    match t with
    | .const n us =>
      if n == ``SlotModel.Cert || n == ``SlotModel.Cert.issue || n == ``SlotModel.Cert.done then
        some (mkApp2 (.const (n.replacePrefix ``SlotModel.Cert ``AvoidCert) us) p site)
      else
        let newName := if srcName.isPrefixOf n then n.replacePrefix srcName dstName
          else if (``SlotModel.Cert).isPrefixOf n then n.replacePrefix slotName dstName
          else n
        if n != newName && env.contains newName then some (.const newName us) else none
    | _ => none

elab "dispatch_check " id:ident : command => do
  let env ← getEnv
  let root := if (`Cert).isPrefixOf id.getId then slotName else srcName
  let src := root ++ id.getId
  let dst := dstName ++ id.getId
  let some (.thmInfo d) := env.find? src | throwError "Expected a theorem at {src}"
  let type := strengthen env d.type
  let value := strengthen env d.value
  liftCoreM (addDecl (.thmDecl { name := dst, type, value, levelParams := d.levelParams }))

end Kernel.Proofs.Direct.SlotModel.SysTransition.Safe
