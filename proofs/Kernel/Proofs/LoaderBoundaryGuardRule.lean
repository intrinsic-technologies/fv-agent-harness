import Lean
import Kernel.Proofs.LoaderBoundaryProtected

namespace Kernel.Proofs.Direct.SlotModel.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxHeartbeats 300000

theorem protectedConst {a : Addr} {n : Nat} {v : BitVec n}
    (mac : Separate a (n/8) 0x62a9c6 6) (flag : Separate a (n/8) 0x62a9d8 4)
    (check : decide (0x222ae0 ≤ a.toNat ∧ a.toNat + n/8 ≤ 0x1a00000) = true) :
    Avoids Protected (Write.store a v).journal := by
  obtain ⟨lo,hi⟩ := of_decide_eq_true check
  exact protectedStore mac flag lo hi

open Lean Elab Command

private def scopeName := `Kernel.Proofs.Direct.SlotModel.LoaderBoundary

private def protectedName (n : Name) : Name := Id.run do
  if n == ``savedRspLog then return ``protectedSavedRsp
  if let .str base s := n then
    if base == scopeName && s.startsWith "log" then
      return .str base ("protected" ++ (s.drop 3).toString)
  return n

private def protect (env : Environment) (e : Expr) : Expr :=
  let p := mkConst ``Protected
  let log := `Kernel.Proofs.Direct.LoaderBoundary.LogCert
  let cert := `Kernel.Proofs.Direct.LoaderBoundary.AvoidCert
  let stores := e.replace fun t =>
    if t.isAppOfArity ``NicExec.SafeJournal.store 5 then
      let eq := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
      some (mkApp (mkAppN (mkConst ``protectedConst) t.getAppArgs) eq)
    else none
  stores.replace fun t =>
    match t with
    | .const n us =>
      if log.isPrefixOf n then some (mkApp (.const (n.replacePrefix log cert) us) p)
      else if n == ``NicExec.SafeJournal then some (mkApp (mkConst ``Avoids) p)
      else if n == ``NicExec.SafeJournal.nil then some (mkApp (mkConst ``Avoids.nil) p)
      else
        let dst := protectedName n
        if dst != n && env.contains dst then some (.const dst us) else none
    | _ => none

elab "boundary_protect " id:ident : command => do
  let env ← getEnv
  let src := scopeName ++ id.getId
  let name := protectedName src
  let some (.thmInfo d) := env.find? src | throwError "Expected a theorem at {src}"
  let type := protect env d.type
  let value := protect env d.value
  liftCoreM (addDecl (.thmDecl { name, type, value, levelParams := d.levelParams }))

end Kernel.Proofs.Direct.SlotModel.LoaderBoundary
