import Kernel.Proofs.ProcessPipeVectorSegments

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Attributed
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessPipeVector
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1300000

abbrev checkFor (slot : Fin 16) (outer : View) (wr : Bool) [Kernel.Proofs.NetworkConfig]
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (C : Prop)
    (J : Addr → UInt8 → Prop) (j : Nat) (a : PlatformState) : Check :=
  CheckAt w e sig C J slot outer wr j a

open Lean Meta Elab Command in
run_cmd do
  let dst := `Kernel.Proofs.Direct.SlotModel.VectorIO.Attributed
  let plans := [``VectorIO.startPlanS,``VectorIO.exitPlanS,``VectorIO.invalidPlanS,``VectorIO.postPlanS,
    ``Writev.startPlanW,``Writev.exitPlanW,``Writev.invalidPlanW,``Writev.postPlanW]
  let changes := [(``SegCheck,``checkFor),(``VectorIO.stackPlanK,``Attributed.stackPlanK),
    (``VectorIO.trackPlanK,``Attributed.trackPlanK)]
  for src in plans do
    let some (.thmInfo d) := (← getEnv).find? src | throwError "Missing vector segment {src}"
    liftTermElabM do
      withLocalDeclD `slot (mkApp (mkConst ``Fin) (mkNatLit 16)) fun slot =>
      withLocalDeclD `outer (mkConst ``Direct.View) fun outer =>
      withLocalDeclD `wr (mkConst ``Bool) fun wr => do
        let params := #[slot,outer,wr]
        let swap := fun (e : Expr) => e.replace fun t =>
          match t with
          | .const n us => (changes.find? (fun p => p.1 == n)).map fun p => mkAppN (.const p.2 us) params
          | _ => none
        let type ← mkForallFVars params (swap d.type)
        let value ← mkLambdaFVars params (swap d.value)
        addDecl (.thmDecl { name := dst ++ src.getString!.toName, type, value, levelParams := d.levelParams })

end Kernel.Proofs.Direct.SlotModel.VectorIO.Attributed
