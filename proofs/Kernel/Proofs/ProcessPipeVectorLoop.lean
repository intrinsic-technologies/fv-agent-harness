import Kernel.Proofs.ProcessPipeVectorInner
import Kernel.Proofs.ProcessPipeVectorPassive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Attributed
open ProcessPipeVector (ReadPlan WritePlan)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

open Lean Meta Elab Command in
run_cmd do
  let dst := `Kernel.Proofs.Direct.SlotModel.VectorIO.Attributed
  let target := fun (n : Name) => dst ++ n.getString!.toName
  let passive := [``VectorIO.startPlanS,``VectorIO.exitPlanS,``VectorIO.invalidPlanS,``VectorIO.postPlanS,
    ``Writev.startPlanW,``Writev.exitPlanW,``Writev.invalidPlanW,``Writev.postPlanW]
  let reads := [``VectorIO.roundPlanS,``VectorIO.loopPlanS,``VectorIO.afterCopyS,``VectorIO.readvTrapPlanS]
  let writes := [``Writev.roundPlanW,``Writev.loopPlanW,``Writev.afterCopyW,``Writev.writevTrapPlanW]
  let fixed := [(``SegCheck,``checkFor),(``VectorIO.stackPlanK,``Attributed.stackPlanK),
    (``VectorIO.bindSegments,``Attributed.bindSegments)] ++ passive.map (fun n => (n,target n))
  let direct := [(``Inner,``ReadEntry),(``Writev.WInner,``WriteEntry),
    (``VectorIO.callPlanS,``Attributed.callPlanS),(``Writev.callPlanW,``Attributed.callPlanW),
    (``Writev.innerPlanW,``Attributed.innerPlanW)] ++ writes.map (fun n => (n,target n))
  for src in reads ++ writes do
    let some (.thmInfo d) := (← getEnv).find? src | throwError "Missing vector body {src}"
    let write := writes.contains src
    liftTermElabM <| forallTelescope d.type fun xs res => do
      let cfg := xs[0]!
      unless (← inferType cfg).isConstOf ``Kernel.Proofs.NetworkConfig do
        throwError "Expected a network configuration as first argument of {src}"
      withLocalDeclD `readBody (mkApp (mkConst ``InnerRead) cfg) fun rd => do
        let getArg (n : Name) : MetaM Expr := do
          for x in xs do
            if (← x.fvarId!.getUserName) == n then return x
          throwError "Missing argument {n} of {src}"
        let i ← getArg `i
        let outer ← if src == reads.getLast! || src == writes.getLast! then do
            pure (mkApp (mkConst ``view) (← getArg `a))
          else getArg `x
        let wr := mkConst (if write then ``Bool.true else ``Bool.false)
        let swap := fun (e : Expr) => e.replace fun t =>
          match t with
          | .app (.const n us) config =>
            if n == ``VectorIO.innerPlanS || reads.contains n then
              some (mkApp2 (.const (target n) us) config rd)
            else none
          | .const n us =>
            if let some (_,m) := fixed.find? (fun p => p.1 == n) then
              some (mkApp3 (.const m us) i outer wr)
            else if let some (_,m) := direct.find? (fun p => p.1 == n) then
              some (.const m us)
            else none
          | _ => none
        let rest := xs.extract 1 xs.size
        let args := if write then rest else #[rd] ++ rest
        let calls := fun (e : Expr) => e.replace fun t =>
          if t.isConstOf ``SysTransition.WriteFileCalls then some (mkApp (mkConst ``InnerWrite) cfg) else none
        let type ← mkForallFVars #[cfg] (calls (← mkForallFVars args (swap res)))

        let mut proof := d.value.beta xs
        if write then
          let orig ← getArg `calls
          proof := proof.replace fun t =>
            if t.isLambda && t.eta == orig then some orig else none
        let value ← mkLambdaFVars #[cfg] (calls (← mkLambdaFVars args (swap proof)))
        addDecl (.thmDecl { name := target src, type, value, levelParams := d.levelParams })

theorem readPlan (body : InnerRead) : ReadPlan := by
  intro w e sig C i sp ret u a he h env ci ready seg fs pool kc
  exact Attributed.readvTrapPlanS body he h env ci ready seg fs pool kc

theorem writePlan (body : InnerWrite) : WritePlan := by
  intro w e sig C i sp ret u a he h env deep ci ready seg fs io kc
  exact Attributed.writevTrapPlanW he h env deep ci body ready seg fs io kc

end Kernel.Proofs.Direct.SlotModel.VectorIO.Attributed
