import Kernel.Proofs.FlowCertTransportEarlyHighIdent

namespace Kernel.Proofs.Direct.NetRun.Early
open X86.Machine X86Proofs
open Lean Meta Elab Command
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

theorem Local.Kernel.Proofs.Direct.LoaderBoundary.LogCert.beforeMac
    {a : Addr} {width : Nat} {v : BitVec width}
    (bound : a.toNat + width/8 ≤ 0x62a9c6) (budget : BudgetSep a (width/8)) :
    Journal (Write.store a v).journal :=
  ⟨_root_.Kernel.Proofs.Direct.LoaderBoundary.LogCert.beforeMac bound, Journal.avoid budget⟩

theorem Cold.nameCopyBudget (r : RoleLoader.Role) : BudgetSep 0x210b20 r.nameSize := by
  have := r.short
  simp only [BudgetSep,BitVec.reduceToNat]
  omega

theorem Cold.nameTermBudget (r : RoleLoader.Role) : BudgetSep r.nameEnd (8/8) := by
  have := r.short
  unfold BudgetSep
  rw [r.nameEnd_nat]
  omega

elab "kept_arg " id:ident : command => do
  let src := `Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.RoleLoader.Cold ++ id.getId
  let dest := `Kernel.Proofs.Direct.NetRun.Early
  let aux := dest ++ `Cold.Arg ++ id.getId
  let some (.thmInfo d) := (← getEnv).find? src | throwError "Missing role proof {src}"
  let sep := if id.getId == `copy_arg then ``Cold.nameCopyBudget else ``Cold.nameTermBudget
  let roleOf (xs : Array Expr) : MetaM Expr := do
    for x in xs do
      if (← inferType x).isConstOf ``RoleLoader.Role then
        return x
    throwError "No selected role for {src}"
  liftTermElabM <| forallTelescope d.type fun xs res => do
    let bound := mkApp (mkConst sep) (← roleOf xs)
    withLocalDeclD `limit (← inferType bound) fun limit => do
      let args := xs.push limit
      let decl : TheoremVal := {
        name := aux, levelParams := d.levelParams
        type := ← mkForallFVars args res
        value := ← mkLambdaFVars args (d.value.beta xs) }
      addDecl (.thmDecl decl)
  let a := mkIdent aux
  elabCommand (← `(command| early_guard_full $a:ident))
  let checked := dest ++ `Local ++ aux
  let some (.thmInfo strengthened) := (← getEnv).find? checked |
    throwError "Missing role certificate {checked}"
  liftTermElabM <| forallTelescope d.type fun xs _ => do
    let bound := mkApp (mkConst sep) (← roleOf xs)
    let applied := mkAppN (mkConst checked (strengthened.levelParams.map Level.param)) (xs.push bound)
    let post ← inferType applied
    unless post.isAppOf ``DirGuard do throwError "Expected guarded execution for {src}"
    let decl : TheoremVal := {
      name := dest ++ `Local ++ src, levelParams := strengthened.levelParams
      type := ← mkForallFVars xs post
      value := ← mkLambdaFVars xs applied }
    addDecl (.thmDecl decl)
end Kernel.Proofs.Direct.NetRun.Early
