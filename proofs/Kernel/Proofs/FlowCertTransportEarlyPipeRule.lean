import Kernel.Proofs.FlowCertTransportEarlyHighInstall

namespace Kernel.Proofs.Direct.NetRun.Early
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Guarantees.Transport
open Lean Meta Elab Command
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

structure Cold.PipeWrites (a : Addr) : Prop where
  active : BudgetSep a 4
  counts : BudgetSep (a + 4) 8
  offsets : BudgetSep (a + 12) 8

structure Cold.FileWrites (a : Addr) : Prop where
  header : BudgetSep a 8
  pipe : BudgetSep (a + 8) 4
  mode : BudgetSep (a + 12) 4
  cursor : BudgetSep (a + 16) 8

structure Cold.FdWrites (a : Addr) : Prop where
  index : BudgetSep a 2
  flags : BudgetSep (a + 2) 1

theorem Cold.pipeWrites {p : Nat} (hi : p < 16) :
    Cold.PipeWrites (pipeAddr FsRun.lm p) := by
  have := FsRun.pipe_nat hi
  constructor <;> unfold BudgetSep
  · omega
  all_goals
    simp only [BitVec.toNat_add, BitVec.reduceToNat]
    rw [Nat.mod_eq_of_lt] <;> omega

theorem Cold.fileWrites {j : Nat} (hi : j < 128) :
    Cold.FileWrites (openFileAddr FsRun.lm j) := by
  have := FsRun.file_nat hi
  constructor <;> unfold BudgetSep
  · omega
  all_goals
    simp only [BitVec.toNat_add, BitVec.reduceToNat]
    rw [Nat.mod_eq_of_lt] <;> omega

theorem Cold.fdWrites (i : Fin 16) (d : Fin 32) :
    Cold.FdWrites (RoleLoader.fd i d) := by
  have := RoleLoader.fd_nat i d
  constructor <;> unfold BudgetSep
  · omega
  all_goals
    simp only [BitVec.toNat_add, BitVec.reduceToNat]
    rw [Nat.mod_eq_of_lt] <;> omega

elab "kept_row " id:ident : command => do
  let path := id.getId
  let src := `Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked ++ path
  let dest := `Kernel.Proofs.Direct.NetRun.Early
  let aux := dest ++ `Cold.Row ++ path
  let some (.thmInfo d) := (← getEnv).find? src | throwError "Missing boot row proof {src}"
  let row (xs : Array Expr) : MetaM Expr := do
    let arg (n : Name) : MetaM Expr := do
      for x in xs do
        if (← x.fvarId!.getDecl).userName == n then return x
      throwError "Missing row parameter {n} in {src}"
    if path == `FsRun.Journal.Create.header then
      mkAppM ``Cold.pipeWrites #[← arg `hi]
    else if (`FsRun.Journal.Create).isPrefixOf path then
      mkAppM ``Cold.fileWrites #[← arg `hi]
    else
      mkAppM ``Cold.fdWrites #[← arg `i, ← arg `d]
  liftTermElabM <| forallTelescope d.type fun xs res => do
    let bound ← row xs
    withLocalDeclD `writes (← inferType bound) fun limit => do
      let args := xs.push limit
      addDecl (.thmDecl {
        name := aux
        levelParams := d.levelParams
        type := ← mkForallFVars args res
        value := ← mkLambdaFVars args (d.value.beta xs) })
  let a := mkIdent aux
  elabCommand (← `(command| early_guard_full $a:ident))
  let checked := dest ++ `Local ++ aux
  let some (.thmInfo step) := (← getEnv).find? checked |
    throwError "Missing guarded row {checked}"
  liftTermElabM <| forallTelescope step.type fun args res => do
    let xs := args.pop
    let proof := mkAppN (mkConst checked (step.levelParams.map Level.param)) (xs.push (← row xs))
    unless res.isAppOf ``DirGuard do throwError "Missing row path in {src}"
    addDecl (.thmDecl {
      name := dest ++ `Local ++ src
      levelParams := step.levelParams
      type := ← mkForallFVars xs res
      value := ← mkLambdaFVars xs proof })
end Kernel.Proofs.Direct.NetRun.Early
